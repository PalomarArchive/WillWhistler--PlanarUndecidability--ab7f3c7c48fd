module

public import Undec.Core.Holant.Problem.CountingTM2CanonicalCellWireProgram
public import Undec.Core.Holant.Problem.CountingVerifierDimensionsProgram
public import Undec.Core.Holant.Complexity.Structured.FixedProgramList
public import Undec.Core.Holant.Complexity.Structured.FramedListMap
public import Undec.Core.Holant.Complexity.Structured.FramedListFlatten
public import Undec.Core.Holant.Complexity.Structured.UnaryRange

/-!
# Source-paid rows of canonical cell-coordinate streams

The palette fixes a finite ordered list of cell categories. A supplied
physical client produces one postfix stream for a binary stack slot and
one such category. A standard-TM2 program applies these clients at all
slots generated from the public source's unary stack width, preserving
row-major order. The client remains explicit: this host does not claim
to print the whole symbolic TM2 transition.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.VerifierCanonicalCellRows

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Problem.TM2CanonicalBitIndex
open Undec.Core.Holant.Problem.TM2CanonicalCellWireProgram

local notation "N" => natBitEncoding
local notation "T" => prodBitEncoding N N
local notation "L" => listBitEncoding T
local notation "R" => listBitEncoding L
local notation "S" => listBitEncoding R
local notation "B" => bitstringEncoding

/-- All fixed cell categories in canonical numeric order. This list
depends on the verifier palette, never on the public width. -/
def cellKinds
    (tm : Turing.FinTM2) (palette : Palette tm) :
    List (CellKind tm) :=
  List.ofFn palette.cell.symm

@[simp] theorem cellKinds_length
    (tm : Turing.FinTM2) (palette : Palette tm) :
    (cellKinds tm palette).length = palette.cellCount := by
  simp [cellKinds]

/-- Run one fixed client for each cell category at a supplied binary
stack slot. -/
noncomputable def slotCells
    (tm : Turing.FinTM2) (palette : Palette tm)
    (client : CellKind tm →
      Program ℕ (List (ℕ × ℕ)) N L) :
    Program ℕ (List (List (ℕ × ℕ))) N R :=
  listFixedPrograms N L
    ((cellKinds tm palette).map client)

@[simp] theorem slotCells_run
    (tm : Turing.FinTM2) (palette : Palette tm)
    (client : CellKind tm →
      Program ℕ (List (ℕ × ℕ)) N L)
    (slot : ℕ) :
    (slotCells tm palette client).run slot =
      (cellKinds tm palette).map
        (fun cell => (client cell).run slot) := by
  simp [slotCells, List.map_map,
    Function.comp_def]

/-- Apply a fixed cell-category client to every stack slot paid for
by the public source's unary width. The nested framed rows are
physically flattened in their canonical order. -/
noncomputable def sourceCells
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (client : CellKind problem.verifierMachine.tm →
      Program ℕ (List (ℕ × ℕ)) N L) :
    Program (List Bool) (List (List (ℕ × ℕ))) B R :=
  (flattenFramedList L).comp
    ((mapFramedList
      (slotCells problem.verifierMachine.tm palette client)).comp
        (unaryRange.comp
          (VerifierDimensionsProgram.sourcePolynomial
            problem.verifierStackPolynomial)))

@[simp] theorem sourceCells_run
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (client : CellKind problem.verifierMachine.tm →
      Program ℕ (List (ℕ × ℕ)) N L)
    (source : List Bool) :
    (sourceCells problem palette client).run source =
      ((List.range
        (problem.verifierStackPolynomial.eval source.length)).map
          (fun slot =>
            (cellKinds problem.verifierMachine.tm palette).map
              (fun cell => (client cell).run slot))).flatten := by
  simp [sourceCells]
  congr 1
  apply List.map_congr_left
  intro slot _
  exact slotCells_run problem.verifierMachine.tm
    palette client slot

/-- Concrete row of canonical one-hot input tokens, one token stream
per cell bit, ordered by slot then fixed cell category. -/
noncomputable def sourceCellInputs
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    Program (List Bool) (List (List (ℕ × ℕ))) B R :=
  sourceCells problem palette
    (inputToken problem.verifierMachine.tm palette)

theorem sourceCellInputs_run
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (sourceCellInputs problem palette).run source =
      ((List.range
        (problem.verifierStackPolynomial.eval source.length)).map
          (fun slot =>
            (cellKinds problem.verifierMachine.tm palette).map
              (fun cell =>
                [(2, palette.labelCount + palette.stateCount +
                  slot * palette.cellCount +
                    (palette.cell cell).val)]))).flatten := by
  simp [sourceCellInputs, sourceCells_run,
    inputToken_run]

/-- At every valid slot, one physical category row is precisely the
postfix stream of the corresponding typed canonical inputs. -/
theorem slotCells_inputTokens
    (tm : Turing.FinTM2) (palette : Palette tm)
    (width : ℕ) (slot : Fin width) :
    (slotCells tm palette (inputToken tm palette)).run
        slot.val =
      (cellKinds tm palette).map
        (fun cell =>
          (BooleanExpression.input
            (palette.wire width
              (.inr (.inr
                ⟨cell.1, slot, cell.2⟩)))).postfixTokens) := by
  rw [slotCells_run]
  apply List.map_congr_left
  intro cell _
  exact inputToken_eq_postfix tm palette width slot cell

/-- Mapping an ordinary numerical range can be viewed as `ofFn`.
This connects the source-paid range host with the typed product
coordinate used by the canonical palette. -/
private theorem range_map_eq_ofFn
    {α : Type*} (count : ℕ) (f : ℕ → α) :
    (List.range count).map f =
      List.ofFn (fun i : Fin count => f i.val) := by
  rw [List.ofFn_eq_map,
    ← List.map_coe_finRange_eq_range,
    List.map_map]
  rfl

/-- The physical slot-major/category-minor order is the ordinary
numeric range of the product dimension. -/
private theorem row_major_range
    {α : Type*} (width cellCount : ℕ)
    (f : ℕ → α) :
    ((List.range width).map fun slot =>
      (List.range cellCount).map
        fun index => f (slot * cellCount + index)).flatten =
      (List.range (width * cellCount)).map f := by
  calc
    _ = (List.ofFn fun slot : Fin width =>
          List.ofFn fun index : Fin cellCount =>
            f (slot.val * cellCount + index.val)).flatten := by
      rw [range_map_eq_ofFn]
      simp_rw [range_map_eq_ofFn]
    _ = List.ofFn
        (fun index : Fin (width * cellCount) =>
          f index.val) := by
      rw [List.ofFn_mul]
    _ = _ := by rw [range_map_eq_ofFn]

/-- The source-paid cell row printer covers the contiguous canonical
cell-wire interval exactly, with no duplicate or omitted position. -/
theorem sourceCellInputs_numericRange
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (sourceCellInputs problem palette).run source =
      (List.range
        ((problem.verifierStackPolynomial.eval source.length) *
          palette.cellCount)).map
        (fun index =>
          [(2, palette.labelCount + palette.stateCount + index)]) := by
  let width := problem.verifierStackPolynomial.eval source.length
  let offset := palette.labelCount + palette.stateCount
  have hrow (slot : ℕ) :
      (cellKinds problem.verifierMachine.tm palette).map
          (fun cell =>
            [(2, palette.labelCount + palette.stateCount +
              slot * palette.cellCount +
                (palette.cell cell).val)]) =
        (List.range palette.cellCount).map
          (fun index =>
            [(2, offset + (slot * palette.cellCount + index))]) := by
    rw [range_map_eq_ofFn]
    simp [cellKinds, List.map_ofFn,
      offset, Nat.add_assoc]
    funext index
    simp
  rw [sourceCellInputs_run]
  change ((List.range width).map
    (fun slot =>
      (cellKinds problem.verifierMachine.tm palette).map
        (fun cell =>
          [(2, palette.labelCount + palette.stateCount +
            slot * palette.cellCount +
              (palette.cell cell).val)]))).flatten =
    (List.range (width * palette.cellCount)).map
      (fun index => [(2, offset + index)])
  simp_rw [hrow]
  exact row_major_range width palette.cellCount
    (fun index => [(2, offset + index)])

end Undec.Core.Holant.Problem.VerifierCanonicalCellRows
