module

public import Undec.Core.Holant.Problem.CountingTableauBitIndex

/-!
# One Boolean formula for a complete fixed-time TM2 tableau

The complete formula conjoins the witness-dependent initial row,
every adjacent totalized transition, and equality of the last row
with a supplied raw target configuration. All local formulas are
reindexed into one witness-plus-tableau wire space. The theorem below
states its exact semantics for any rectangular Boolean row assignment,
without assuming the alleged rows are valid machine encodings.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.TM2WholeTableauFormula

open scoped Classical
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem.BooleanExpression
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2TransitionRelationCircuit
open Undec.Core.Holant.Problem.TM2InitialRelationCircuit
open Undec.Core.Holant.Problem.TM2TargetRowCircuit
open Undec.Core.Holant.Problem.TableauBitIndex

/-- The ordered list of all adjacent-row equations. -/
noncomputable def transitionTerms
    (tm : Turing.FinTM2) (witnessLength time width : ℕ) :
    List (BooleanExpression
      (witnessLength + (time + 1) * rowBits tm width)) :=
  List.ofFn (fun index : Fin time =>
    (transitionFormula tm width).reindex
      (transitionMap witnessLength time
        (rowBits tm width) index))

/-- The complete finite tableau test, including raw final target. -/
noncomputable def formula
    (tm : Turing.FinTM2)
    (alphabet : Alphabet → tm.Γ tm.k₀)
    (source : List Bool) (witnessLength time width : ℕ)
    (target : tm.Cfg) :
    BooleanExpression
      (witnessLength + (time + 1) * rowBits tm width) :=
  .conj
    ((initialRelationFormula tm alphabet source
      witnessLength width).reindex
        (initialMap witnessLength time (rowBits tm width)))
    (.conj
      (bigAnd (transitionTerms tm witnessLength time width))
      ((targetFormula tm width target).reindex
        (finalMap witnessLength time (rowBits tm width))))

private theorem transitionTerms_eval_true_iff
    (tm : Turing.FinTM2) (witnessLength time width : ℕ)
    (witness : Fin witnessLength → Bool)
    (rows : Fin (time + 1) → Fin (rowBits tm width) → Bool) :
    (bigAnd (transitionTerms tm witnessLength time width)).eval
        (input witnessLength time (rowBits tm width)
          witness rows) = true ↔
      ∀ index : Fin time,
        (transitionFormula tm width).eval
          (Fin.append (rows ⟨index.val, by omega⟩)
            (rows ⟨index.val + 1, by omega⟩)) = true := by
  rw [bigAnd_eval_true_iff]
  constructor
  · intro hall index
    have hterm := hall
      ((transitionFormula tm width).reindex
        (transitionMap witnessLength time
          (rowBits tm width) index))
      (by simp [transitionTerms])
    rw [reindex_eval,
      input_transitionMap] at hterm
    exact hterm
  · intro hall term hterm
    obtain ⟨index, _, rfl⟩ := by
      simpa [transitionTerms] using
        (List.mem_ofFn' (fun index : Fin time =>
          (transitionFormula tm width).reindex
            (transitionMap witnessLength time
              (rowBits tm width) index)) term).mp hterm
    rw [reindex_eval, input_transitionMap]
    exact hall index

/-- Exact semantics of the complete Boolean formula on an arbitrary
raw tableau bit assignment. -/
theorem formula_eval_true_iff
    (tm : Turing.FinTM2)
    (alphabet : Alphabet → tm.Γ tm.k₀)
    (source : List Bool) (witnessLength time width : ℕ)
    (target : tm.Cfg)
    (witness : Fin witnessLength → Bool)
    (rows : Fin (time + 1) → Fin (rowBits tm width) → Bool) :
    (formula tm alphabet source witnessLength time width
      target).eval
        (input witnessLength time (rowBits tm width)
          witness rows) = true ↔
      (initialRelationFormula tm alphabet source
        witnessLength width).eval
          (Fin.append witness (rows ⟨0, by omega⟩)) = true ∧
      (∀ index : Fin time,
        (transitionFormula tm width).eval
          (Fin.append (rows ⟨index.val, by omega⟩)
            (rows ⟨index.val + 1, by omega⟩)) = true) ∧
      (targetFormula tm width target).eval
        (rows ⟨time, by omega⟩) = true := by
  simp only [formula, BooleanExpression.eval,
    Bool.and_eq_true_iff, reindex_eval,
    input_initialMap, input_finalMap]
  rw [transitionTerms_eval_true_iff]

end Undec.Core.Holant.Problem.TM2WholeTableauFormula
