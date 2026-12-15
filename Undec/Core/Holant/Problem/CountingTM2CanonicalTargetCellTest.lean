module

public import Undec.Core.Holant.Problem.CountingVerifierCanonicalInitialRelationPostfix
public import Undec.Core.Holant.Complexity.Structured.FramedListSelect
public import Undec.Core.Holant.Complexity.Structured.Finite

/-!
# Physical target-cell truth tests on canonical stack slots

A fixed target configuration has a finite physical stack word. For a
fixed cell category, its one-hot truth values are a construction-time
finite Boolean list with a fixed blank default. A physical indexed
selector reads the binary slot and prints the corresponding Boolean
constant token. The typed theorem relates this raw comparison to the
supported bounded-configuration bit predicate.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.TM2CanonicalTargetCellTest

open scoped Classical
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2CanonicalBitIndex
open Undec.Core.Holant.Problem.SymbolicCellPostfixProgram

local notation "N" => natBitEncoding
local notation "T" => prodBitEncoding N N
local notation "L" => listBitEncoding T

/-- Raw optional stack-cell comparison, meaningful even when the
target configuration is not supported by the finite one-hot code. -/
noncomputable def rawBit
    (tm : Turing.FinTM2) (target : tm.Cfg)
    (cell : CellKind tm) (slot : ℕ) : Bool :=
  decide ((target.stk cell.1)[slot]? =
    cell.2.map Subtype.val)

/-- Fixed truth table for the physically present stack symbols. -/
noncomputable def presentTable
    (tm : Turing.FinTM2) (target : tm.Cfg)
    (cell : CellKind tm) : List Bool :=
  (target.stk cell.1).map
    (fun symbol =>
      decide ((some symbol : Option (tm.Γ cell.1)) =
        cell.2.map Subtype.val))

/-- Fixed comparison value past the end of the target stack. -/
noncomputable def blankValue
    (tm : Turing.FinTM2) (cell : CellKind tm) : Bool :=
  decide ((none : Option (tm.Γ cell.1)) =
    cell.2.map Subtype.val)

theorem table_getD
    (tm : Turing.FinTM2) (target : tm.Cfg)
    (cell : CellKind tm) (slot : ℕ) :
    (presentTable tm target cell)[slot]?.getD
        (blankValue tm cell) =
      rawBit tm target cell slot := by
  simp only [presentTable, List.getElem?_map]
  cases h : (target.stk cell.1)[slot]? with
  | none => simp [rawBit, blankValue, h]
  | some symbol => simp [rawBit, h]

/-- Physical Boolean selector over the fixed target word. -/
noncomputable def truthProgram
    (tm : Turing.FinTM2) (target : tm.Cfg)
    (cell : CellKind tm) :
    Program ℕ Bool N boolBitEncoding := by
  let table : Program _ _ N
      (listBitEncoding boolBitEncoding) :=
    constant N (listBitEncoding boolBitEncoding)
      (presentTable tm target cell)
  exact (selectFramedListGetD boolBitEncoding
    (blankValue tm cell)).comp
      ((Program.identity N).fanout table)

@[simp] theorem truthProgram_run
    (tm : Turing.FinTM2) (target : tm.Cfg)
    (cell : CellKind tm) (slot : ℕ) :
    (truthProgram tm target cell).run slot =
      rawBit tm target cell slot := by
  simp [truthProgram, table_getD]

/-- Physical selector followed by a finite Boolean-to-token printer. -/
noncomputable def program
    (tm : Turing.FinTM2) (target : tm.Cfg)
    (cell : CellKind tm) :
    Program ℕ (List (ℕ × ℕ)) N L :=
  (ofFiniteDomain boolBitEncoding L boolToken).comp
    (truthProgram tm target cell)

@[simp] theorem program_run
    (tm : Turing.FinTM2) (target : tm.Cfg)
    (cell : CellKind tm) (slot : ℕ) :
    (program tm target cell).run slot =
      boolToken (rawBit tm target cell slot) := by
  simp [program]

/-- Under a supplied support-and-width proof, the raw finite table
is exactly the typed one-hot target bit. -/
theorem rawBit_eq_bits
    (tm : Turing.FinTM2) (target : tm.Cfg)
    (width : ℕ)
    (hbounded :
      Undec.Core.Holant.Problem.TM2FiniteAlphabet.CfgSupported tm
        (Undec.Core.Holant.Problem.TM2FiniteAlphabet.machineReachableSymbols tm)
        target ∧
      ∀ k : tm.K, (target.stk k).length ≤ width)
    (cell : CellKind tm) (slot : Fin width) :
    rawBit tm target cell slot.val =
      bits tm width ⟨target, hbounded⟩
        (.inr (.inr
          ⟨cell.1, slot, cell.2⟩)) := by
  change decide ((target.stk cell.1)[slot.val]? =
      cell.2.map Subtype.val) =
    decide (TM2FiniteBitCoding.slot tm width
      ⟨target, hbounded⟩ cell.1 slot = cell.2)
  have hval := TM2FiniteBitCoding.slot_val tm width
    (⟨target, hbounded⟩ : BoundedCfg tm width)
    cell.1 slot
  rw [← hval]
  apply Bool.decide_congr
  constructor
  · intro h
    exact (Option.map_injective Subtype.val_injective) h
  · intro h
    rw [h]

end Undec.Core.Holant.Problem.TM2CanonicalTargetCellTest
