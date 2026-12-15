module

public import Undec.SingleConstraint.BinaryMatchingPolynomials
public import Undec.SingleConstraint.BinaryRootMultiplicity
public import Undec.SingleConstraint.BalancedMatching
public import Undec.SingleConstraint.BinaryTwoRootSum

/-! Extracting a nonvanishing power sum from a balanced set of roots. -/

@[expose] public section

namespace Undec.SingleConstraint

open MvPolynomial
open scoped BigOperators

variable {K : Type} [Field K]

/-- For a nonzero finite tuple, Newton's identities detect a nonzero power sum
within the number of entries. -/
theorem exists_nonzero_powerSum [CharZero K] {α : Type} [Fintype α] (values : α → K)
    (nonzero : ∃ i, values i ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ k ≤ Fintype.card α ∧ ∑ i, values i ^ k ≠ 0 := by
  classical
  by_contra! allZero
  let size := Fintype.card α
  have elementary (k : ℕ) (hk : 0 < k) (bound : k ≤ size) :
      aeval values (esymm α K k) = 0 := by
    have h := congrArg (aeval values) (mul_esymm_eq_sum α K k)
    simp only [map_mul, map_sum, map_pow, map_neg, map_one, map_natCast, psum, aeval_X] at h
    have rhs :
        (∑ a ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun a => a.1 < k),
          (-1 : K)^a.1 * aeval values (esymm α K a.1) * ∑ i, values i ^ a.2) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      have q := Finset.mem_filter.mp ha
      have total := Finset.HasAntidiagonal.mem_antidiagonal.mp q.1
      rw [allZero a.2 (by omega) (by omega), mul_zero]
    rw [rhs, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hk.ne')
  let p := ∏ i, (Polynomial.X + Polynomial.C (values i))
  have degree : p.natDegree ≤ size := by
    exact (Polynomial.natDegree_prod_le _ _).trans (by simp [size])
  have coeff (i : ℕ) (bound : i ≤ size) : p.coeff i = aeval values (esymm α K (size - i)) := by
    unfold p
    rw [Finset.prod_X_add_C_coeff (h := by simpa [size] using bound)]
    simp only [esymm, map_sum, map_prod, aeval_X, Finset.card_univ, size]
  have p_eq : p = Polynomial.X^size := by
    apply Polynomial.ext
    intro i
    rw [Polynomial.coeff_X_pow]
    by_cases equal : i = size
    · subst i
      rw [ite_eq_left rfl, coeff size le_rfl, Nat.sub_self, esymm_zero, map_one]
    · rw [ite_eq_right equal]
      by_cases lower : i < size
      · rw [coeff i lower.le, elementary (size - i) (by omega) (by omega)]
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨a, ha⟩ := nonzero
  have root : p.eval (-values a) = 0 := by
    unfold p
    rw [Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    simp
  rw [p_eq, Polynomial.eval_pow, Polynomial.eval_X] at root
  exact pow_ne_zero _ (neg_ne_zero.mpr ha) root

private theorem coordinates_of_factorization {n : ℕ} (p : BinaryForm K n) (rows : Fin n → Fin 2 → K)
    (factor : (∏ i, binaryLinearForm (rows i)) = p.val) :
    binaryCoefficients n p = productBinaryCoefficients rows := by
  funext i
  change (binaryAffine K p.val).coeff i = _
  rw [← factor]
  rfl

/-- A balanced multiset of projective roots has a pairing in which every
determinant is nonzero. -/
theorem exists_nonzero_binaryMatchingValue {j : ℕ} (rows : Fin (2 * j) → Fin 2 → K)
    (nonzero : ∀ i, rows i ≠ 0)
    (balanced : ∀ i, Nat.card {l // binaryRootDet (rows i) (rows l) = 0} ≤ j) :
    ∃ e : BinaryPairing j, binaryMatchingValue rows e ≠ 0 := by
  let label (i : Fin (2 * j)) := Associates.mk (binaryLinearForm (rows i))
  have same (i l : Fin (2 * j)) : label l = label i ↔ binaryRootDet (rows i) (rows l) = 0 := by
    constructor
    · intro eq
      apply (binaryLinearForm_dvd_iff (nonzero i)).mp
      apply Associates.mk_dvd_mk.mp
      change label i ∣ label l
      rw [eq]
    · intro zero
      have forward := (binaryLinearForm_dvd_iff (nonzero i)).mpr zero
      have backward : binaryLinearForm (rows l) ∣ binaryLinearForm (rows i) := by
        apply (binaryLinearForm_dvd_iff (nonzero l)).mpr
        rw [binaryRootDet_swap (rows l) (rows i), zero, neg_zero]
      exact Associates.mk_eq_mk_iff_associated.mpr (associated_of_dvd_dvd backward forward)
  have count i : Nat.card {l // label l = label i} ≤ j :=
    (Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) (same i))).trans_le (balanced i)
  obtain ⟨e, distinct⟩ := balancedMatching j label count
  refine ⟨e, ?_⟩
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact pow_ne_zero _ (fun h => distinct i ((same (e (i, 1)) (e (i, 0))).mpr
    (by rw [binaryRootDet_swap (rows (e (i, 1))) (rows (e (i, 0))), h, neg_zero])))

/-- Balanced roots give a nonvanishing homogeneous invariant of positive degree. -/
theorem exists_nonvanishing_binaryMatchingInvariant [CharZero K] [IsAlgClosed K] {j : ℕ}
    (positive : 0 < j) (p : BinaryForm K (2 * j)) (rows : Fin (2 * j) → Fin 2 → K)
    (factor : (∏ i, binaryLinearForm (rows i)) = p.val) (nonzero : ∀ i, rows i ≠ 0)
    (balanced : ∀ i, Nat.card {l // binaryRootDet (rows i) (rows l) = 0} ≤ j) :
    ∃ k : ℕ, 0 < k ∧ ∃ q : MvPolynomial (Fin (2 * j + 1)) K,
      q.IsHomogeneous k ∧ IsBinaryInvariant q ∧ aeval (binaryCoefficients (2 * j) p) q ≠ 0 := by
  obtain ⟨k, hk, _, powerSum⟩ :=
    exists_nonzero_powerSum (binaryMatchingValue rows) (exists_nonzero_binaryMatchingValue rows nonzero balanced)
  obtain ⟨q, homogeneous, invariant, values⟩ := exists_binaryMatchingInvariant positive (K := K) k
  exact ⟨2 * k, by omega, q, homogeneous, invariant,
    by rwa [coordinates_of_factorization p rows factor, values]⟩

/-- The first determinant sum gives a nonvanishing quadratic invariant
when two projective roots account for all the factors. -/
theorem exists_quadratic_binaryMatchingInvariant [CharZero K] [IsAlgClosed K] {j : ℕ}
    (positive : 0 < j) (p : BinaryForm K (2 * j)) (rows : Fin (2 * j) → Fin 2 → K)
    (factor : (∏ i, binaryLinearForm (rows i)) = p.val) (nonzero : ∀ i, rows i ≠ 0)
    (balanced : ∀ i, Nat.card {l // binaryRootDet (rows i) (rows l) = 0} ≤ j)
    (i₀ i₁ : Fin (2 * j))
    (covers : ∀ i, binaryRootDet (rows i₀) (rows i) = 0 ∨ binaryRootDet (rows i₁) (rows i) = 0) :
    ∃ q : MvPolynomial (Fin (2 * j + 1)) K,
      q.IsHomogeneous 2 ∧ IsBinaryInvariant q ∧ aeval (binaryCoefficients (2 * j) p) q ≠ 0 := by
  have nonvanishing := sum_binaryMatchingValue_ne_zero_of_two_roots rows nonzero i₀ i₁ covers
    (exists_nonzero_binaryMatchingValue rows nonzero balanced)
  obtain ⟨q, homogeneous, invariant, values⟩ := exists_binaryMatchingInvariant positive (K := K) 1
  refine ⟨q, by simpa only [Nat.mul_one] using homogeneous, invariant, ?_⟩
  rw [coordinates_of_factorization p rows factor, values]
  simpa only [pow_one] using nonvanishing

end Undec.SingleConstraint
