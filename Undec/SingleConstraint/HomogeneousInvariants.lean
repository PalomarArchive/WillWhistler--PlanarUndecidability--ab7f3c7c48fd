module

public import Undec.SingleConstraint.GenericOrbitCoefficients

/-! Extracting homogeneous invariant functions from a polynomial invariant. -/

@[expose] public section

namespace Undec.SingleConstraint

open MvPolynomial
open scoped BigOperators

variable {K : Type} [Field K]

private noncomputable def scaledPolynomial {σ : Type*} (x : σ → K) (q : MvPolynomial σ K) :
    Polynomial K := aeval (fun i => Polynomial.X * Polynomial.C (x i)) q

private theorem scaledPolynomial_eval {σ : Type*} (x : σ → K) (q : MvPolynomial σ K) (t : K) :
    (scaledPolynomial x q).eval t = aeval (fun i => t * x i) q := by
  change Polynomial.aeval t (aeval (fun i => Polynomial.X * Polynomial.C (x i)) q) = _
  rw [comp_aeval_apply]
  simp only [map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_self_apply]

private theorem scaledPolynomial_coeff {σ : Type*} [Fintype σ] (x : σ → K) (q : MvPolynomial σ K)
    (k : ℕ) : (scaledPolynomial x q).coeff k = aeval x (homogeneousComponent k q) := by
  have monomial (i : ℕ) :
      scaledPolynomial x (homogeneousComponent i q) =
        Polynomial.X^i * Polynomial.C (aeval x (homogeneousComponent i q)) := by
    unfold scaledPolynomial
    rw [aeval_scale_homogeneous (homogeneousComponent_isHomogeneous i q)]
    let embed : K →ₐ[K] Polynomial K := Polynomial.CAlgHom
    exact congrArg (Polynomial.X^i * ·) (comp_aeval_apply x embed _).symm
  have expanded : scaledPolynomial x q = ∑ i ∈ Finset.range (q.totalDegree + 1),
      scaledPolynomial x (homogeneousComponent i q) := by
    unfold scaledPolynomial
    rw [← map_sum, sum_homogeneousComponent]
  rw [expanded, Polynomial.finsetSum_coeff]
  by_cases hk : k < q.totalDegree + 1
  · rw [Finset.sum_eq_single k]
    · rw [monomial, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow_self, one_mul]
    · intro i _ different
      rw [monomial, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, ite_eq_right different.symm, zero_mul]
    · exact fun h => False.elim (h (Finset.mem_range.mpr hk))
  · rw [homogeneousComponent_eq_zero k q (by omega : q.totalDegree < k), map_zero]
    apply Finset.sum_eq_zero
    intro i hi
    have different : k ≠ i := by
      have := Finset.mem_range.mp hi
      omega
    rw [monomial, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, ite_eq_right different, zero_mul]

/-- Every homogeneous part of a polynomial invariant is invariant. -/
theorem isBinaryInvariant_homogeneousComponent [Infinite K] {n : ℕ}
    (q : MvPolynomial (Fin (n + 1)) K) (invariant : IsBinaryInvariant q) (k : ℕ) :
    IsBinaryInvariant (homogeneousComponent k q) := by
  intro g p
  let x := binaryCoefficients n (binaryRepresentation n g p)
  let y := binaryCoefficients n p
  have eq : scaledPolynomial x q = scaledPolynomial y q := by
    apply sub_eq_zero.mp
    apply Polynomial.zero_of_eval_zero
    intro t
    rw [Polynomial.eval_sub, sub_eq_zero, scaledPolynomial_eval, scaledPolynomial_eval]
    have coord₁ : (fun i => t * x i) = binaryCoefficients n (binaryRepresentation n g (t • p)) := by
      rw [map_smul, map_smul]
      rfl
    have coord₂ : (fun i => t * y i) = binaryCoefficients n (t • p) := by
      rw [map_smul]
      rfl
    rw [coord₁, coord₂]
    exact invariant g (t • p)
  have h := congrArg (fun f : Polynomial K => f.coeff k) eq
  simpa only [scaledPolynomial_coeff] using h

/-- A polynomial invariant that vanishes at one form but is nonzero at
the origin has a nonvanishing homogeneous part of positive degree. -/
theorem exists_nonvanishing_homogeneousComponent [Infinite K] {n m : ℕ}
    (p : BinaryForm K n) (q : MvPolynomial (Fin (n + 1)) K) (degree : q.totalDegree ≤ m)
    (invariant : IsBinaryInvariant q) (zero : aeval (binaryCoefficients n p) q = 0)
    (origin : q.constantCoeff ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ k ≤ m ∧ ∃ r : MvPolynomial (Fin (n + 1)) K,
      r.IsHomogeneous k ∧ IsBinaryInvariant r ∧ aeval (binaryCoefficients n p) r ≠ 0 := by
  let x := binaryCoefficients n p
  have const : aeval x (homogeneousComponent 0 q) = q.constantCoeff := by
    rw [homogeneousComponent_zero, aeval_C, Algebra.algebraMap_self_apply, constantCoeff_eq]
  suffices positive : ∃ k : ℕ, 0 < k ∧ k ≤ q.totalDegree ∧ aeval x (homogeneousComponent k q) ≠ 0 by
    obtain ⟨k, hk, bound, nonzero⟩ := positive
    exact ⟨k, hk, bound.trans degree, homogeneousComponent k q, homogeneousComponent_isHomogeneous k q,
      isBinaryInvariant_homogeneousComponent q invariant k, nonzero⟩
  by_contra! noPositive
  have h := congrArg (aeval (R := K) x) (sum_homogeneousComponent q)
  rw [map_sum, Finset.sum_eq_single (0 : ℕ)] at h
  · rw [const, zero] at h
    exact origin h
  · intro k hk hne
    exact noPositive k (Nat.pos_of_ne_zero hne) (by have := Finset.mem_range.mp hk; omega)
  · exact fun h => False.elim (h (Finset.mem_range.mpr (Nat.zero_lt_succ _)))

end Undec.SingleConstraint
