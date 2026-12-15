module

public import Undec.SingleConstraint.BinaryFactorization

/-! A positive even-degree form with balanced roots has at least two distinct roots. -/

@[expose] public section

namespace Undec.SingleConstraint

open MvPolynomial
open scoped BigOperators

variable {K : Type} [Field K]

/-- A balanced factorization either has three distinct factor roots, or exactly two roots cover it. -/
theorem binaryFactors_three_or_two {j : ℕ} (hj : 0 < j) (p : BinaryForm K (2 * j))
    (factors : Fin (2 * j) → Fin 2 → K)
    (hp : (∏ i, binaryLinearForm (factors i)) = p.val)
    (balanced : ∀ i, Nat.card {l : Fin (2 * j) // binaryRootDet (factors i) (factors l) = 0} ≤ j) :
    HasThreeDistinctLinearFactors p.val ∨
      ∃ i₀ i₁, binaryRootDet (factors i₀) (factors i₁) ≠ 0 ∧
        ∀ i, binaryRootDet (factors i₀) (factors i) = 0 ∨ binaryRootDet (factors i₁) (factors i) = 0 := by
  classical
  let i₀ : Fin (2 * j) := ⟨0, by omega⟩
  obtain ⟨i₁, h₀₁⟩ : ∃ i₁, binaryRootDet (factors i₀) (factors i₁) ≠ 0 := by
    by_contra! same
    have bound := balanced i₀
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype, same] at bound
    omega
  by_cases covers : ∀ i, binaryRootDet (factors i₀) (factors i) = 0 ∨
      binaryRootDet (factors i₁) (factors i) = 0
  · exact Or.inr ⟨i₀, i₁, h₀₁, covers⟩
  · push Not at covers
    obtain ⟨i₂, h₀₂, h₁₂⟩ := covers
    have distinct (i l : Fin (2 * j)) (h : binaryRootDet (factors i) (factors l) ≠ 0) : i ≠ l :=
      fun e => h (by rw [e, binaryRootDet_self])
    have hs : binaryRootDet (factors i₂) (factors i₁) ≠ 0 := by
      rw [binaryRootDet_swap (factors i₂) (factors i₁), neg_ne_zero]
      exact h₁₂
    left
    refine ⟨factors i₀, factors i₁, factors i₂, h₀₁, hs, h₀₂, ?_⟩
    rw [← hp]
    have divides := Finset.prod_dvd_prod_of_subset {i₀, i₁, i₂} Finset.univ
      (fun i => binaryLinearForm (factors i)) (Finset.subset_univ _)
    simpa [distinct _ _ h₀₁, distinct _ _ h₀₂, distinct _ _ h₁₂, mul_assoc] using divides

end Undec.SingleConstraint
