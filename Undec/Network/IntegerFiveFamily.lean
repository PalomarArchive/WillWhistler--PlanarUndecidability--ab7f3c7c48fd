module

public import Undec.Network.IntegerFiveClosing
public import Undec.Network.IntegerFiveHardness
public import Undec.Network.IntegerFiveInfinite
public import Undec.Network.IntegerFiveReadings
public import Undec.Network.IntegerFiveTutte

/-! The five-value family with entries zero, one, and negative one. -/

@[expose] public section

namespace Undec.IntegerFiveValues

open FiveValues Network.Caps
open SmallPresentationStatements (FP Word)

variable {n m : ℕ} (P : FP n m) [Group.IsPerfect P.Group]
  (hn : ∀ i, TwoLetters.displayed P i ≠ 1) (hi : Function.Injective (TwoLetters.displayed P))

theorem family_equalities (w : Word n) : (family P hn hi w).equalities = true := rfl

theorem family_right (w : Word n) : (family P hn hi w).right = [] := rfl

/-- A trivial input has a closed nonzero witness containing the designated switch. -/
theorem family_closure (w : Word n) (trivial : P.wordProblem w) :
    ∃ c : Code, c.IsNetwork (family P hn hi w) ∧ c.Contains 0 ∧ holant (family P hn hi w) c ≠ 0 := by
  let relations := relatorWords P hn hi
  let word := Reflection.testString P hn hi w
  have dual : Function.Involutive dualIndex := by
    intro i
    fin_cases i <;> decide
  have trivial' : wordValue dualIndex (Network.ClosingUp.relators relations) word = 1 :=
    testString_wordValue P hn hi w trivial
  have product : Network.ConjugateProduct
      (List.replicate 1 (wordValue dualIndex (Network.ClosingUp.relators relations) word)) 1 := by
    rw [trivial', List.replicate_one]
    exact ⟨[1], List.Perm.refl _, by simp⟩
  obtain ⟨picture⟩ := numbered_picture_of_conjugateProduct dualIndex dual _ _ Nat.one_pos product
  obtain ⟨ω, primitive⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar 3
  have palette : family P hn hi w = allEqualitiesPalette ((word :: relations ++ relations.map inverseString).map realTile) := by
    change allEqualitiesPalette (family P hn hi w).left = _
    rw [family_left]
    rfl
  rw [palette]
  exact exists_odd_closure (Reflection.alphabet P hn hi) ω primitive relations word (odd_testString P hn hi w)
    (fun _ => odd_relatorWord P hn hi) picture

/-- The switch vanishes precisely on the nonidentity words. -/
theorem family_vanishes_iff (w : Word n) : (family P hn hi w).Vanishes 0 ↔ ¬ P.wordProblem w := by
  obtain ⟨ω, primitive⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar 3
  refine ⟨fun vanishes trivial => ?_, family_vanishes P hn hi ω primitive w⟩
  obtain ⟨c, network, contains, nonzero⟩ := family_closure P hn hi w trivial
  exact nonzero (vanishes c network contains)

theorem family_not_finiteType (w : Word n) : ¬ (family P hn hi w).FiniteType := by
  let Q := presentation (Setting.familyCode (background P hn hi) (switch P hn hi w))
  obtain ⟨j, atj⟩ := family_cubic P hn hi w
  have bound : j.val < Q.denotation.left.length := by
    change j.val < (Q.palette.left.map (Signature.map Q.intoQbar)).length
    rw [List.length_map]
    exact j.isLt
  have atoms : Q.denotation.left.get ⟨j.val, bound⟩ =
      cubicTensor Qbar := by
    have map_cubic : (cubicTensor Q.K).map Q.intoQbar = cubicTensor Qbar := by
      apply congrArg (Signature.mk 3)
      funext x
      exact map_intCast Q.intoQbar (cubicEntry x)
    change (Q.palette.left.map (Signature.map Q.intoQbar)).get ⟨j.val, bound⟩ = _
    simpa only [List.get_eq_getElem, List.getElem_map] using
      (congrArg (Signature.map Q.intoQbar) atj).trans map_cubic
  rw [← family_presentation P hn hi w]
  exact not_finiteType_of_cubic (p := Q.denotation) rfl rfl _ atoms

theorem family_hard (w : Word n) : (family P hn hi w).SharpPHard := by
  let Q := presentation (Setting.familyCode (background P hn hi) (switch P hn hi w))
  obtain ⟨j, atj⟩ := family_cubic P hn hi w
  rw [← family_presentation P hn hi w]
  exact Q.sharpPHard_of_truthTableHard (cubic_truthTableHard Q rfl rfl j atj)

/-- Theorem 9.20. The fixed integer background is hard and has infinite type
for every word. The nonzero switch vanishes precisely for nontrivial words. -/
theorem family_results :
    Computable (fun w : Word n => Setting.familyCode (background P hn hi) (switch P hn hi w)) ∧
    (∃ a b : ℕ, ∀ w : Word n, (switch P hn hi w).1.val ≤ a * w.length + b) ∧
    ∀ w : Word n,
      (family P hn hi w).equalities = true ∧ (family P hn hi w).right = [] ∧
      (∀ S ∈ (family P hn hi w).left, ∀ x, S.table x ∈ ({0, 1, -1} : Set Qbar)) ∧
      (setting.tensor (switch P hn hi w)).table ≠ 0 ∧
      ((family P hn hi w).Vanishes 0 ↔ ¬ P.wordProblem w) ∧
      (family P hn hi w).SharpPHard ∧ ¬ (family P hn hi w).FiniteType := by
  obtain ⟨ω, primitive⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar 3
  exact ⟨familyCode_computable P hn hi, switch_arity_linear P hn hi, fun w =>
    ⟨family_equalities P hn hi w, family_right P hn hi w, family_entries P hn hi w,
      switch_nonzero P hn hi ω primitive w, family_vanishes_iff P hn hi w,
      family_hard P hn hi w, family_not_finiteType P hn hi w⟩⟩

end Undec.IntegerFiveValues
