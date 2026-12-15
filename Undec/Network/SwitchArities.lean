module

public import Undec.Group.WordLengths
public import Undec.Network.FiveValuePalette
public import Undec.Network.StandardPalettes

/-! Affine arity bounds for the literal switch codes. -/

@[expose] public section

namespace Undec

open SmallPresentationStatements (FP)
open SmallPresentationStatements.Word (subst power inverse gen length_power length_subst_le_max)

variable {n m : ℕ}

private theorem TwoLetters.length_positiveCode (word : Word 2) :
    (positiveCode word).length ≤ 3 * word.length := by
  induction word with
  | nil => simp [positiveCode]
  | cons a w ih =>
    have size : (TwoLetters.positiveBlock a).length ≤ 3 := by
      obtain ⟨i, b⟩ := a
      fin_cases i <;> cases b <;> decide
    simp only [positiveCode, List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ] at ih ⊢
    exact Nat.add_le_add size ih |>.trans_eq (Nat.add_comm _ _)

theorem TwoValues.switch_arity_le (n : ℕ) : ∃ A B : ℕ, ∀ w : Word n, (switch w).1.val ≤ A * w.length + B := by
  let C := Finset.univ.sup fun i : Fin n => (TwoLetters.generatorCode i).length
  refine ⟨27 * C, 48, fun w => ?_⟩
  have size : (TwoLetters.pairCode w).length = 3 * (subst TwoLetters.generatorCode w).length + 4 := by
    simp only [TwoLetters.pairCode, List.length_append, inverse, List.length_map, List.length_reverse,
      length_power, gen, List.length_cons, List.length_nil]
    omega
  have upper : (subst TwoLetters.generatorCode w).length ≤ C * w.length :=
    length_subst_le_max TwoLetters.generatorCode w
  change (TwoLetters.positiveCode (power (TwoLetters.pairCode w) 3)).length + 12 ≤ _
  apply (Nat.add_le_add_right (TwoLetters.length_positiveCode _) 12).trans
  simp only [length_power, size, Nat.mul_assoc]
  change _ ≤ 27 * (C * w.length) + 48
  omega

theorem ThreeInvolutions.testString_length_le (n : ℕ) :
    ∃ A B : ℕ, ∀ w : Word n, (testString w).length ≤ A * w.length + B := by
  let C := Finset.univ.sup fun i : Fin n => (generatorCode i).length
  let t := stableCode.length
  refine ⟨12 * C, 18 * t, fun w => ?_⟩
  have upper : (subst generatorCode w).length ≤ C * w.length := length_subst_le_max generatorCode w
  have size : (windowCode w).length = 4 * (subst generatorCode w).length + 6 * t := by
    simp only [windowCode, inverse, List.length_append, List.length_map, List.length_reverse, length_power, t]
    omega
  simp only [testString, List.length_map, length_power, size, Nat.mul_assoc]
  change _ ≤ 12 * (C * w.length) + 18 * t
  omega

theorem ThreeValues.switch_arity_le (n : ℕ) : ∃ A B : ℕ, ∀ w : Word n, (switch w).1.val ≤ A * w.length + B := by
  obtain ⟨A, B, upper⟩ := ThreeInvolutions.testString_length_le n
  exact ⟨A, B + 6, fun w => by
    change (ThreeInvolutions.testString w).length + 6 ≤ _
    exact (Nat.add_le_add_right (upper w) 6).trans_eq (Nat.add_assoc _ _ _)⟩

theorem FiveValues.switch_arity_le (P : FP n m) [Group.IsPerfect P.Group]
    (hn : ∀ i, TwoLetters.displayed P i ≠ 1) (hi : Function.Injective (TwoLetters.displayed P)) :
    ∃ A B : ℕ, ∀ w : Word n, (switch P hn hi w).1.val ≤ A * w.length + B := by
  let C := Finset.univ.sup fun i : Fin n => (liftCode P hn hi i).length
  let t := liftedStableCode.length
  refine ⟨28 * C, 42 * t + 8, fun w => ?_⟩
  have upper : (subst (liftCode P hn hi) w).length ≤ C * w.length :=
    length_subst_le_max (liftCode P hn hi) w
  have size : (windowCode P hn hi w).length = 4 * (subst (liftCode P hn hi) w).length + 6 * t := by
    simp only [windowCode, inverse, List.length_append, List.length_map, List.length_reverse, length_power, t]
    omega
  change (testString P hn hi w).length + 8 ≤ _
  simp only [testString, testCode, List.length_map, length_power, size, Nat.mul_assoc]
  omega

end Undec
