module

public import Undec.Network.SixValueEasy
public import Undec.Network.SixValueHard
public import Undec.Network.SwitchArities
public import Undec.Network.FamilyAssembly

/-! The planar CSP switch family on six values. -/

@[expose] public section

namespace Undec.SixValues

open SmallPresentationStatements (FP)
open ThreeInvolutions (testString)

variable {n m : ℕ}

/-- The switch arity is bounded by an affine function depending only on the number of base generators. -/
theorem switch_arity_le (n : ℕ) : ∃ A B : ℕ, ∀ w : Word n, (switch w).1.val ≤ A * w.length + B := by
  obtain ⟨A, B, upper⟩ := ThreeInvolutions.testString_length_le n
  exact ⟨A, B + 4, fun w => by
    change (testString w).length + 4 ≤ _
    exact (Nat.add_le_add_right (upper w) 4).trans_eq (Nat.add_assoc _ _ _)⟩

/-- A complete base word problem gives the specified six-value switch family. -/
theorem isSwitchFamily (P : FP n m) (complete : Sigma01Complete P.wordProblem)
    (hn : ∀ i, TwoLetters.displayed P i ≠ 1) (hi : Function.Injective (TwoLetters.displayed P)) :
    IsSwitchFamily setting (List.ofFn P.relator) (background P) (switch : Word n → TensorCode) := by
  refine ⟨Sigma01Complete.not_computable (publicWordProblem_complete P complete), switch_computable, ?_, ?_⟩
  · intro w nontrivial
    exact easy P hn hi w (fun trivial => nontrivial ((wordProblem_iff_isTrivialWord P w).mp trivial))
  · intro w trivial
    exact hard P hn hi w ((wordProblem_iff_isTrivialWord P w).mpr trivial)

/-- The six-value family exists with the integer tiles and an affine switch arity bound. -/
theorem family_results :
    ∃ (n m : ℕ) (P : FP n m), Sigma01Complete P.wordProblem ∧
      IsSwitchFamily setting (List.ofFn P.relator) (background P) (switch : Word n → TensorCode) ∧
      (∀ (word : List (Fin 3)) (x : Fin word.length → Fin 6),
        (wordTile Qbar word).table x ∈ ({0, 1, -1} : Set Qbar)) ∧
      ∃ A B : ℕ, ∀ w : Word n, (switch w).1.val ≤ A * w.length + B := by
  obtain ⟨P, complete, _, hn, hi⟩ := exists_perfect_base_group
  exact ⟨_, _, P, complete, isSwitchFamily P complete hn hi, wordTile_entries, switch_arity_le _⟩

end Undec.SixValues
