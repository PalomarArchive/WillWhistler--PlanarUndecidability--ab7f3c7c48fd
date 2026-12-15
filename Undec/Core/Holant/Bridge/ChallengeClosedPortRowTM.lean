module

public import Undec.Core.Holant.Bridge.ChallengeClosedRawFormula
public import Undec.Core.Holant.Complexity.Structured.Basic
public import Undec.Core.Holant.Complexity.Structured.FramedList
public import Undec.Core.Holant.Complexity.Structured.FramedListMap
public import Undec.Core.Holant.Complexity.Structured.FramedListAppend
public import Undec.Core.Holant.Complexity.Structured.ProductRouting
public import Undec.Core.Holant.Complexity.TM2.NatShift
public import Undec.Core.Holant.Complexity.EncodingTransport
public import Undec.Core.Holant.Statement.RawCodeEncoding

/-!
# Polynomial-time reversed port rows for the closed input diagram

A closed numeric vertex writes its ports in reverse order, with a flag
rank `2 * edge + side`. This module composes existing finite-index erasure,
framed-list reversal, and binary shifts into a concrete TM2 program for one
complete row, then maps it over both row lists. The complete raw record
constructor remains a separate operation.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge.ClosedPortRowTM

open Undec.Core.Holant
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

/-- Erasing `Fin e` bounds does not change any port-list bit. -/
theorem finPorts_encode_eq (e : ℕ)
    (ports : List (Fin e)) :
    (listBitEncoding natBitEncoding).encode
        (ports.map Fin.val) =
      (listBitEncoding (finBitEncoding e)).encode ports := by
  exact listBitEncoding_encode_map_of_encode_eq
    (finBitEncoding e) natBitEncoding Fin.val
    (fun edge => by rfl) ports

/-- The identity TM2 on the common bytes reinterprets a bounded port list
as a list of natural-number ranks. -/
noncomputable def finPortsProgram (e : ℕ) :
    Program (List (Fin e)) (List ℕ)
      (listBitEncoding (finBitEncoding e))
      (listBitEncoding natBitEncoding) where
  run := fun ports => ports.map Fin.val
  outputSize :=
    PolynomialOutputSize.transport_encoding
      (inputMap := fun ports : List (Fin e) => ports.map Fin.val)
      (function := fun ports : List (Fin e) => ports.map Fin.val)
      (finPorts_encode_eq e)
      (fun _ => rfl)
      (Program.identity (listBitEncoding natBitEncoding)).outputSize
  polytime :=
    PolytimeComputable.transport_encoding
      (inputMap := fun ports : List (Fin e) => ports.map Fin.val)
      (function := fun ports : List (Fin e) => ports.map Fin.val)
      (finPorts_encode_eq e)
      (fun _ => rfl)
      (Program.identity (listBitEncoding natBitEncoding)).polytime

private theorem ofFn_reverse {α : Type}
    (values : List α) :
    List.ofFn (fun index : Fin values.length =>
      values.get (Fin.rev index)) = values.reverse := by
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    simp [List.getElem_ofFn, List.getElem_reverse,
      Fin.val_rev]
    congr 1
    omega

/-- The numeric row formula is list reversal followed by the corresponding
binary shift of each edge index. -/
theorem closedPortIndexRow_eq {e : ℕ}
    (side : Bool) (row : Row e) :
    closedPortIndexRow side row =
      row.ports.reverse.map
        (fun edge => 2 * edge.val + side.toNat) := by
  unfold closedPortIndexRow
  calc
    _ = (List.ofFn fun port : Fin row.ports.length =>
          row.ports.get (Fin.rev port)).map
            (fun edge => 2 * edge.val + side.toNat) := by
      rw [List.map_ofFn]
      rfl
    _ = row.ports.reverse.map
          (fun edge => 2 * edge.val + side.toNat) := by
      rw [ofFn_reverse]

/-- A proof-carrying program for one complete row's physical port table. -/
noncomputable def program (e : ℕ) (side : Bool) :
    Program (List (Fin e)) (List ℕ)
      (listBitEncoding (finBitEncoding e))
      (listBitEncoding natBitEncoding) := by
  let shift : Program ℕ ℕ natBitEncoding natBitEncoding :=
    if side then TM2NatShift.doubleAddOneProgram
    else TM2NatShift.doubleProgram
  exact (mapFramedList shift).comp
    ((reverseFramedList natBitEncoding).comp
      (finPortsProgram e))

/-- The program's semantic function is exactly the row table used by the
proof-free closed-shape constructor. -/
theorem program_run {e : ℕ}
    (side : Bool) (row : Row e) :
    (program e side).run row.ports =
      closedPortIndexRow side row := by
  rw [closedPortIndexRow_eq]
  cases side <;>
    simp [program, finPortsProgram, TM2NatShift.doubleProgram,
      TM2NatShift.doubleAddOneProgram, List.map_map,
      Function.comp_def]

/-- A row's official Boolean encoding is the product encoding of its
label and port list. The existing product projection therefore extracts
the ports without a new machine. -/
noncomputable def rowPortsProgram (e : ℕ) :
    Program (Row e) (List (Fin e))
      (rowBitEncoding e)
      (listBitEncoding (finBitEncoding e)) where
  run := Row.ports
  outputSize :=
    PolynomialOutputSize.transport_encoding
      (inputMap := fun row : Row e => (row.label, row.ports))
      (function := Row.ports)
      (fun _ => rfl)
      (fun _ => rfl)
      (projectSecond natBitEncoding
        (listBitEncoding (finBitEncoding e))).outputSize
  polytime :=
    PolytimeComputable.transport_encoding
      (inputMap := fun row : Row e => (row.label, row.ports))
      (function := Row.ports)
      (fun _ => rfl)
      (fun _ => rfl)
      (projectSecond natBitEncoding
        (listBitEncoding (finBitEncoding e))).polytime

/-- Transform a complete statement row, discarding its label after reading
its ordered ports. -/
noncomputable def labelledRowProgram (e : ℕ) (side : Bool) :
    Program (Row e) (List ℕ)
      (rowBitEncoding e)
      (listBitEncoding natBitEncoding) :=
  (program e side).comp (rowPortsProgram e)

@[simp] theorem labelledRowProgram_run {e : ℕ}
    (side : Bool) (row : Row e) :
    (labelledRowProgram e side).run row =
      closedPortIndexRow side row := by
  exact program_run side row

/-- Transform every row of one bipartition side, retaining nullary rows as
empty port tables. -/
noncomputable def sidePortRowsProgram (e : ℕ) (side : Bool) :
    Program (List (Row e)) (List (List ℕ))
      (listBitEncoding (rowBitEncoding e))
      (listBitEncoding (listBitEncoding natBitEncoding)) :=
  mapFramedList (labelledRowProgram e side)

@[simp] theorem sidePortRowsProgram_run {e : ℕ}
    (side : Bool) (rows : List (Row e)) :
    (sidePortRowsProgram e side).run rows =
      rows.map (closedPortIndexRow side) := by
  rw [sidePortRowsProgram, mapFramedList_run]
  simp

/-- Run the side transformations in parallel and append their framed
outputs. -/
noncomputable def bothSidesPortRowsProgram (e : ℕ) :
    Program
      (List (Row e) × List (Row e))
      (List (List ℕ))
      (prodBitEncoding
        (listBitEncoding (rowBitEncoding e))
        (listBitEncoding (rowBitEncoding e)))
      (listBitEncoding (listBitEncoding natBitEncoding)) :=
  (appendFramedList (listBitEncoding natBitEncoding)).comp
    (Program.parallel (sidePortRowsProgram e false)
      (sidePortRowsProgram e true))

/-- The complete raw port-flag table, including left and right nullary
rows, is produced by this polynomial-time program from the two encoded
row lists. -/
theorem bothSidesPortRowsProgram_run (code : RawCode) :
    (bothSidesPortRowsProgram code.edgeCount).run
        (code.left, code.right) =
      (closedRawShape code).portFlag := by
  simp [bothSidesPortRowsProgram, closedRawShape]

end Undec.Core.Holant.Bridge.ClosedPortRowTM
