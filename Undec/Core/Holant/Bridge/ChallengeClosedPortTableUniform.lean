module

public import Undec.Core.Holant.Bridge.ChallengeClosedPortRowTM

/-!
# A uniform machine for the closed diagram's port table

The dependent `RawCode` encoding writes each bounded edge index with the
same bits as its natural rank. Its outer sigma frame is also the ordinary
product frame of the edge count and the encoded row-list pair. We transport
one fixed structured program on proof-free natural rows across these exact
byte equalities. In particular, the resulting TM2 is uniform as the edge
count varies between inputs.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge.ClosedPortTableUniform

open Undec.Core.Holant
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

abbrev FlatRow := ℕ × List ℕ

def flatRowEncoding : BitEncoding FlatRow :=
  prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)

def flattenRow {e : ℕ} (row : Row e) : FlatRow :=
  (row.label, row.ports.map Fin.val)

def flattenCode (code : RawCode) :
    ℕ × (List FlatRow × List FlatRow) :=
  (code.edgeCount,
    (code.left.map flattenRow, code.right.map flattenRow))

def flatSidesEncoding :
    BitEncoding (List FlatRow × List FlatRow) :=
  prodBitEncoding
    (listBitEncoding flatRowEncoding)
    (listBitEncoding flatRowEncoding)

def flatCodeEncoding :
    BitEncoding (ℕ × (List FlatRow × List FlatRow)) :=
  prodBitEncoding natBitEncoding flatSidesEncoding

theorem flattenRow_encode_eq {e : ℕ} (row : Row e) :
    flatRowEncoding.encode (flattenRow row) =
      (rowBitEncoding e).encode row := by
  change (prodBitEncoding natBitEncoding
      (listBitEncoding natBitEncoding)).encode
        (row.label, row.ports.map Fin.val) =
    (prodBitEncoding natBitEncoding
      (listBitEncoding (finBitEncoding e))).encode
        (row.label, row.ports)
  simp only [prodBitEncoding_encode]
  rw [ClosedPortRowTM.finPorts_encode_eq]

theorem flattenRows_encode_eq {e : ℕ}
    (rows : List (Row e)) :
    (listBitEncoding flatRowEncoding).encode
        (rows.map flattenRow) =
      (listBitEncoding (rowBitEncoding e)).encode rows := by
  exact listBitEncoding_encode_map_of_encode_eq
    (rowBitEncoding e) flatRowEncoding flattenRow
    (fun row => flattenRow_encode_eq row) rows

/-- The official decodable Boolean raw-code encoding is byte-for-byte the
flat nested-product encoding after erasing finite-index proofs. -/
theorem flattenCode_encode_eq (code : RawCode) :
    flatCodeEncoding.encode (flattenCode code) =
      rawCodeBitEncoding.encode code := by
  change productFirstFrame (natBitEncoding.encode code.edgeCount) ++
      (flatSidesEncoding.encode
        (code.left.map flattenRow, code.right.map flattenRow)) =
    productFirstFrame (natBitEncoding.encode code.edgeCount) ++
      ((prodBitEncoding
        (listBitEncoding (rowBitEncoding code.edgeCount))
        (listBitEncoding (rowBitEncoding code.edgeCount))).encode
          (code.left, code.right))
  simp only [flatSidesEncoding, prodBitEncoding_encode]
  rw [flattenRows_encode_eq code.left,
    flattenRows_encode_eq code.right]

/-- Reverse a natural-number row and number its flags by side. -/
noncomputable def naturalRowProgram (side : Bool) :
    Program (List ℕ) (List ℕ)
      (listBitEncoding natBitEncoding)
      (listBitEncoding natBitEncoding) :=
  (mapFramedList
      (if side then TM2NatShift.doubleAddOneProgram
       else TM2NatShift.doubleProgram)).comp
    (reverseFramedList natBitEncoding)

@[simp] theorem naturalRowProgram_run
    (side : Bool) (ports : List ℕ) :
    (naturalRowProgram side).run ports =
      ports.reverse.map
        (fun edge => 2 * edge + side.toNat) := by
  cases side <;>
    simp [naturalRowProgram,
      TM2NatShift.doubleProgram,
      TM2NatShift.doubleAddOneProgram]

noncomputable def flatRowProgram (side : Bool) :
    Program FlatRow (List ℕ)
      flatRowEncoding
      (listBitEncoding natBitEncoding) :=
  (naturalRowProgram side).comp
    (projectSecond natBitEncoding
      (listBitEncoding natBitEncoding))

noncomputable def flatSideProgram (side : Bool) :
    Program (List FlatRow) (List (List ℕ))
      (listBitEncoding flatRowEncoding)
      (listBitEncoding (listBitEncoding natBitEncoding)) :=
  mapFramedList (flatRowProgram side)

noncomputable def flatSidesProgram :
    Program (List FlatRow × List FlatRow) (List (List ℕ))
      flatSidesEncoding
      (listBitEncoding (listBitEncoding natBitEncoding)) :=
  (appendFramedList (listBitEncoding natBitEncoding)).comp
    (Program.parallel (flatSideProgram false)
      (flatSideProgram true))

noncomputable def flatCodeProgram :
    Program (ℕ × (List FlatRow × List FlatRow))
      (List (List ℕ))
      flatCodeEncoding
      (listBitEncoding (listBitEncoding natBitEncoding)) :=
  flatSidesProgram.comp
    (projectSecond natBitEncoding flatSidesEncoding)

private theorem flatRowProgram_flattenRow {e : ℕ}
    (side : Bool) (row : Row e) :
    (flatRowProgram side).run (flattenRow row) =
      closedPortIndexRow side row := by
  rw [ClosedPortRowTM.closedPortIndexRow_eq]
  change (naturalRowProgram side).run
      (row.ports.map Fin.val) = _
  rw [naturalRowProgram_run]
  simp [List.map_reverse, List.map_map,
    Function.comp_def]

/-- The uniform flat program computes the proof-free closed port table on
the flattened form of every dependent statement code. -/
theorem flatCodeProgram_run (code : RawCode) :
    flatCodeProgram.run (flattenCode code) =
      (closedRawShape code).portFlag := by
  change flatSidesProgram.run
      (code.left.map flattenRow, code.right.map flattenRow) =
    (closedRawShape code).portFlag
  change (code.left.map flattenRow).map
      (fun row => (flatRowProgram false).run row) ++
    (code.right.map flattenRow).map
      (fun row => (flatRowProgram true).run row) =
    (closedRawShape code).portFlag
  simp [closedRawShape, List.map_map,
    Function.comp_def, flatRowProgram_flattenRow]

/-- One standard TM2 program computes the complete raw port-flag table
directly from the official Boolean `RawCode` encoding for all edge counts. -/
noncomputable def program :
    Program RawCode (List (List ℕ))
      rawCodeBitEncoding
      (listBitEncoding (listBitEncoding natBitEncoding)) where
  run := fun code => (closedRawShape code).portFlag
  outputSize :=
    PolynomialOutputSize.transport_encoding
      (inputMap := flattenCode)
      (function := fun code : RawCode => (closedRawShape code).portFlag)
      flattenCode_encode_eq
      (fun code => by rw [flatCodeProgram_run code])
      flatCodeProgram.outputSize
  polytime :=
    PolytimeComputable.transport_encoding
      (inputMap := flattenCode)
      (function := fun code : RawCode => (closedRawShape code).portFlag)
      flattenCode_encode_eq
      (fun code => by rw [flatCodeProgram_run code])
      flatCodeProgram.polytime

@[simp] theorem program_run (code : RawCode) :
    program.run code = (closedRawShape code).portFlag :=
  rfl

theorem closedRawShape_portFlag_polytime :
    PolytimeComputable rawCodeBitEncoding
      (listBitEncoding (listBitEncoding natBitEncoding))
      (fun code : RawCode => (closedRawShape code).portFlag) :=
  program.polytime

theorem closedRawShape_portFlag_polynomialOutputSize :
    PolynomialOutputSize rawCodeBitEncoding
      (listBitEncoding (listBitEncoding natBitEncoding))
      (fun code : RawCode => (closedRawShape code).portFlag) :=
  program.outputSize

end Undec.Core.Holant.Bridge.ClosedPortTableUniform
