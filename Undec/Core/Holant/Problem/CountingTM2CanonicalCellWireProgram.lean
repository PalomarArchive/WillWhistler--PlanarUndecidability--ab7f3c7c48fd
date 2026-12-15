module

public import Undec.Core.Holant.Problem.CountingTM2CanonicalBitIndex
public import Undec.Core.Holant.Problem.CountingBooleanExpressionPostfix
public import Undec.Core.Holant.Complexity.Structured.NaturalMultiplication
public import Undec.Core.Holant.Complexity.Structured.Natural
public import Undec.Core.Holant.Complexity.Structured.FramedListSingleton

/-!
# Width-uniform physical arithmetic for canonical cell wires

For a fixed verifier palette and a fixed stack-symbol category, the
canonical wire at slot `i` is a fixed offset plus `i * cellCount`.
This module realizes that arithmetic on a binary slot index by an
actual polynomial-time standard-TM2 program. It has no dependency on
a width-specific `Fintype.equivFin` choice.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.TM2CanonicalCellWireProgram

open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2CanonicalBitIndex

local notation "N" => natBitEncoding
local notation "T" => prodBitEncoding N N
local notation "L" => listBitEncoding T

/-- Canonical numeric wire for a fixed cell category at a variable
physical stack slot. -/
noncomputable def wire
    (tm : Turing.FinTM2) (palette : Palette tm)
    (cell : CellKind tm) :
    Program ℕ ℕ N N := by
  let scaled : Program ℕ ℕ N N :=
    multiplication.comp
      ((Program.identity N).fanout
        (constant N N palette.cellCount))
  let offset : Program ℕ ℕ N N :=
    constant N N
      (palette.labelCount + palette.stateCount +
        (palette.cell cell).val)
  exact (add.comp (scaled.fanout offset)).transport
    (fun slot => palette.labelCount + palette.stateCount +
      slot * palette.cellCount + (palette.cell cell).val)
    (by intro slot
        simp [scaled, offset]
        omega)

@[simp] theorem wire_run
    (tm : Turing.FinTM2) (palette : Palette tm)
    (cell : CellKind tm) (slot : ℕ) :
    (wire tm palette cell).run slot =
      palette.labelCount + palette.stateCount +
        slot * palette.cellCount +
          (palette.cell cell).val := rfl

/-- Exact link to the typed canonical bit at any valid slot. -/
theorem wire_eq_palette_wire
    (tm : Turing.FinTM2) (palette : Palette tm)
    (width : ℕ) (slot : Fin width)
    (cell : CellKind tm) :
    (wire tm palette cell).run slot.val =
      (palette.wire width
        (.inr (.inr
          ⟨cell.1, slot, cell.2⟩))).val := by
  rw [wire_run, Palette.wire_cell_val]

/-- Physical singleton postfix input token for the selected cell. -/
noncomputable def inputToken
    (tm : Turing.FinTM2) (palette : Palette tm)
    (cell : CellKind tm) :
    Program ℕ (List (ℕ × ℕ)) N L :=
  (singletonFramedList T).comp
    ((constant N N 2).fanout (wire tm palette cell))

@[simp] theorem inputToken_run
    (tm : Turing.FinTM2) (palette : Palette tm)
    (cell : CellKind tm) (slot : ℕ) :
    (inputToken tm palette cell).run slot =
      [(2, (wire tm palette cell).run slot)] := rfl

theorem inputToken_eq_postfix
    (tm : Turing.FinTM2) (palette : Palette tm)
    (width : ℕ) (slot : Fin width)
    (cell : CellKind tm) :
    (inputToken tm palette cell).run slot.val =
      (BooleanExpression.input
        (palette.wire width
          (.inr (.inr
            ⟨cell.1, slot, cell.2⟩)))).postfixTokens := by
  rw [inputToken_run, wire_eq_palette_wire]
  rfl

end Undec.Core.Holant.Problem.TM2CanonicalCellWireProgram
