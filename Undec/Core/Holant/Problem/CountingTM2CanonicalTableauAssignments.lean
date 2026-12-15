module

public import Undec.Core.Holant.Problem.CountingTM2CanonicalFormulaComparison
public import Undec.Core.Holant.Problem.CountingTM2WholeTableauCorrectness
public import Undec.Core.Holant.Problem.CountingTableauBitEquiv

/-!
# Bijection of old and canonical complete tableau assignments

Reordering every row by the fixed canonical bit palette gives an
equivalence on rectangular raw Boolean tableaux and on complete flat
circuit inputs. The existing unique-extension theorem transfers
through that equivalence, so the number of satisfying assignments
is unchanged. This is the counting justification for replacing the
old width-dependent wire order in a future physical printer.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.TM2CanonicalBitIndex

open scoped Classical
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2TransitionRelationCircuit
open Undec.Core.Holant.Problem.TM2WholeTableauFormula
open Undec.Core.Holant.Problem.TM2WholeTableauCorrectness
open Undec.Core.Holant.Problem.TableauBitIndex
open Undec.Core.Holant.Problem.BooleanExpression

/-- Reorder every row of a rectangular raw tableau independently. -/
noncomputable def Palette.rowsEquiv
    {tm : Turing.FinTM2}
    (palette : Palette tm) (width time : ℕ) :
    (Fin (time + 1) → Fin (rowBits tm width) → Bool) ≃
      (Fin (time + 1) →
        Fin (palette.dimension width) → Bool) where
  toFun rows step := palette.toCanonical width (rows step)
  invFun rows step := palette.toOld width (rows step)
  left_inv := by
    intro rows
    funext step
    simp
  right_inv := by
    intro rows
    funext step
    simp

@[simp] theorem Palette.rowsEquiv_apply
    {tm : Turing.FinTM2}
    (palette : Palette tm) (width time : ℕ)
    (rows : Fin (time + 1) →
      Fin (rowBits tm width) → Bool)
    (step : Fin (time + 1)) :
    palette.rowsEquiv width time rows step =
      palette.toCanonical width (rows step) := rfl

/-- Reorder every row in a complete flat witness/tableau input,
leaving witness bits fixed. -/
noncomputable def Palette.flatEquiv
    {tm : Turing.FinTM2}
    (palette : Palette tm)
    (witnessLength time width : ℕ) :
    (Fin (witnessLength +
      (time + 1) * rowBits tm width) → Bool) ≃
      (Fin (witnessLength +
        (time + 1) * palette.dimension width) → Bool) :=
  ((inputEquiv witnessLength time
    (rowBits tm width)).symm.trans
      (Equiv.prodCongr
        (Equiv.refl (Fin witnessLength → Bool))
        (palette.rowsEquiv width time))).trans
          (inputEquiv witnessLength time
            (palette.dimension width))

@[simp] theorem Palette.flatEquiv_input
    {tm : Turing.FinTM2}
    (palette : Palette tm)
    (witnessLength time width : ℕ)
    (witness : Fin witnessLength → Bool)
    (rows : Fin (time + 1) →
      Fin (rowBits tm width) → Bool) :
    palette.flatEquiv witnessLength time width
        (TableauBitIndex.input witnessLength time
          (rowBits tm width) witness rows) =
      TableauBitIndex.input witnessLength time
        (palette.dimension width) witness
          (palette.rowsEquiv width time rows) := by
  simp [Palette.flatEquiv,
    inputEquiv, Palette.rowsEquiv,
    decodeWitness_input, decodeRows_input]

/-- The transported truth value on canonical flat inputs. The
existing old formula is used here only to state and prove semantic
comparison, not as the public word that a TM2 must print. -/
noncomputable def Palette.transportEval
    {tm : Turing.FinTM2}
    (palette : Palette tm)
    (witnessLength time width : ℕ)
    (expr : BooleanExpression
      (witnessLength + (time + 1) * rowBits tm width))
    (assignment : Fin (witnessLength +
      (time + 1) * palette.dimension width) → Bool) : Bool :=
  expr.eval
    ((palette.flatEquiv witnessLength time width).symm
      assignment)

/-- Satisfying flat inputs of any old formula correspond exactly to
satisfying inputs of its transported canonical truth function. -/
noncomputable def Palette.acceptingEquiv
    {tm : Turing.FinTM2}
    (palette : Palette tm)
    (witnessLength time width : ℕ)
    (expr : BooleanExpression
      (witnessLength + (time + 1) * rowBits tm width)) :
    {assignment : Fin (witnessLength +
      (time + 1) * rowBits tm width) → Bool //
        expr.eval assignment = true} ≃
      {assignment : Fin (witnessLength +
        (time + 1) * palette.dimension width) → Bool //
          palette.transportEval witnessLength time width
            expr assignment = true} :=
  (palette.flatEquiv witnessLength time width).subtypeEquiv
    (by intro assignment; simp [Palette.transportEval])

/-- Exact equality of satisfying-assignment counts for the old and
canonical flat row orders. -/
theorem Palette.acceptingCount_eq
    {tm : Turing.FinTM2}
    (palette : Palette tm)
    (witnessLength time width : ℕ)
    (expr : BooleanExpression
      (witnessLength + (time + 1) * rowBits tm width)) :
    Fintype.card
      {assignment : Fin (witnessLength +
        (time + 1) * rowBits tm width) → Bool //
          expr.eval assignment = true} =
      Fintype.card
        {assignment : Fin (witnessLength +
          (time + 1) * palette.dimension width) → Bool //
            palette.transportEval witnessLength time width
              expr assignment = true} :=
  Fintype.card_congr
    (palette.acceptingEquiv witnessLength time width expr)

/-- On a canonical rectangular assignment, the transported complete
tableau relation has exactly the old truth value on the inverse row
permutation. -/
theorem Palette.transportEval_input
    {tm : Turing.FinTM2}
    (palette : Palette tm)
    (witnessLength time width : ℕ)
    (expr : BooleanExpression
      (witnessLength + (time + 1) * rowBits tm width))
    (witness : Fin witnessLength → Bool)
    (rows : Fin (time + 1) →
      Fin (palette.dimension width) → Bool) :
    palette.transportEval witnessLength time width expr
      (TableauBitIndex.input witnessLength time
        (palette.dimension width) witness rows) =
      expr.eval
        (TableauBitIndex.input witnessLength time
          (rowBits tm width) witness
            ((palette.rowsEquiv width time).symm rows)) := by
  unfold Palette.transportEval
  have hinput := palette.flatEquiv_input
    witnessLength time width witness
      ((palette.rowsEquiv width time).symm rows)
  have hcanonical :
      palette.flatEquiv witnessLength time width
        (TableauBitIndex.input witnessLength time
          (rowBits tm width) witness
            ((palette.rowsEquiv width time).symm rows)) =
      TableauBitIndex.input witnessLength time
        (palette.dimension width) witness rows := by
    simpa only [Equiv.apply_symm_apply] using hinput
  have hinverse := congrArg
    (palette.flatEquiv witnessLength time width).symm
      hcanonical
  simp only [Equiv.symm_apply_apply] at hinverse
  exact congrArg expr.eval hinverse.symm

/-- The old unique-extension theorem is unchanged by canonical row
reordering: every accepted witness has exactly its one canonical
tableau, and rejected witnesses have none. -/
theorem Palette.transportFormula_eval_iff
    (tm : Turing.FinTM2)
    (palette : Palette tm)
    (alphabet : Alphabet → tm.Γ tm.k₀)
    (source : List Bool) (witnessLength time width : ℕ)
    (target : tm.Cfg)
    (witness : Fin witnessLength → Bool)
    (expected : Fin (time + 1) → BoundedCfg tm width)
    (hzero : (expected ⟨0, by omega⟩).val =
      Turing.initList tm
        ((encodeBitPair (source, List.ofFn witness)).map
          alphabet))
    (hstep : ∀ index : Fin time,
      (expected ⟨index.val + 1, by omega⟩).val =
        Undec.Core.Holant.Problem.TM2DeterministicTableau.totalStep
          tm.step (expected ⟨index.val, by omega⟩).val)
    (rows : Fin (time + 1) →
      Fin (palette.dimension width) → Bool) :
    palette.transportEval witnessLength time width
        (formula tm alphabet source witnessLength time width
          target)
        (TableauBitIndex.input witnessLength time
          (palette.dimension width) witness rows) = true ↔
      rows = (fun index => palette.vector width
        (expected index)) ∧
        (expected ⟨time, by omega⟩).val = target := by
  rw [palette.transportEval_input]
  rw [formula_eval_iff_canonical_and_target
    tm alphabet source witnessLength time width target
      witness expected hzero hstep]
  have hcanonical :
      palette.rowsEquiv width time
        (fun index => bitVector tm width (expected index)) =
      (fun index => palette.vector width (expected index)) := by
    funext index
    exact (palette.vector_eq_toCanonical width
      (expected index)).symm
  constructor
  · rintro ⟨hrows, htarget⟩
    constructor
    · calc
        rows = palette.rowsEquiv width time
            ((palette.rowsEquiv width time).symm rows) := by simp
        _ = palette.rowsEquiv width time
              (fun index => bitVector tm width
                (expected index)) := congrArg _ hrows
        _ = (fun index => palette.vector width
              (expected index)) := hcanonical
    · exact htarget
  · rintro ⟨hrows, htarget⟩
    constructor
    · calc
        (palette.rowsEquiv width time).symm rows =
            (palette.rowsEquiv width time).symm
              (fun index => palette.vector width
                (expected index)) := congrArg _ hrows
        _ = (fun index => bitVector tm width
              (expected index)) := by
              rw [← hcanonical]
              simp
    · exact htarget

end Undec.Core.Holant.Problem.TM2CanonicalBitIndex
