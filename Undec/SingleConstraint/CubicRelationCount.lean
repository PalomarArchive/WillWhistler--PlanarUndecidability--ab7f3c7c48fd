module

public import Undec.SingleConstraint.CubicCount

/-! Counting independent monomials below a distinguished relation degree. -/

@[expose] public section

namespace Undec.SingleConstraint

open MvPolynomial
open scoped Classical BigOperators

private abbrev MonomialIndex (m i : ℕ) :=
  Fin m × ↥((Finset.univ : Finset (Fin 4)).finsuppAntidiag i)

private noncomputable def monomialIndexExponent {m i : ℕ} (x : MonomialIndex m i) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cases x.1.val (x.2.val ∘ Fin.succ))

@[simp] private theorem exponent_first {m i : ℕ} (x : MonomialIndex m i) :
    monomialIndexExponent x 0 = x.1.val := by
  simp [monomialIndexExponent]

@[simp] private theorem exponent_rest {m i : ℕ} (x : MonomialIndex m i) (j : Fin 3) :
    monomialIndexExponent x j.succ = x.2.val j.succ := by
  simp [monomialIndexExponent]

private theorem monomialIndex_sum {m i : ℕ} (x : MonomialIndex m i) : ∑ j, x.2.val j = i :=
  (Finset.mem_finsuppAntidiag.mp x.2.property).1

private theorem monomialIndexExponent_injective (m i : ℕ) :
    Function.Injective (monomialIndexExponent (m := m) (i := i)) := by
  intro x y eq
  have atZero := congrArg (fun e : Fin 4 →₀ ℕ => e 0) eq
  simp only [exponent_first] at atZero
  have rest (j : Fin 3) : x.2.val j.succ = y.2.val j.succ := by
    simpa only [exponent_rest] using congrArg (fun e : Fin 4 →₀ ℕ => e j.succ) eq
  refine Prod.ext (Fin.ext atZero) (Subtype.ext (Finsupp.ext fun j => ?_))
  refine Fin.cases ?_ rest j
  have sum := (monomialIndex_sum x).trans (monomialIndex_sum y).symm
  simp only [Fin.sum_univ_succ, rest] at sum
  omega

private theorem monomialIndexExponent_degree {m i : ℕ} (x : MonomialIndex m i) :
    (monomialIndexExponent x).degree ≤ m - 1 + i := by
  have sum := monomialIndex_sum x
  rw [Fin.sum_univ_succ] at sum
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ]
  simp only [exponent_first, exponent_rest]
  have lt := x.1.isLt
  omega

private theorem monomialIndex_card (m i : ℕ) :
    Fintype.card (MonomialIndex m i) = m * (i + 3).choose 3 := by
  simp only [MonomialIndex, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
    Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ]
  rw [show 4 + i - 1 = i + 3 by omega]
  exact congrArg (m * ·) (Nat.choose_symm_add (a := i) (b := 3))

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

private theorem independent_monomials {m i : ℕ} (hm : 0 < m) (f : Fin 4 → R)
    (ker : ∀ p : MvPolynomial (Fin 4) K, p.degreeOf 0 < m → aeval f p = 0 → p = 0) :
    LinearIndependent K (fun x : MonomialIndex m i => aeval f (monomial (monomialIndexExponent x) (1 : K))) := by
  apply Fintype.linearIndependent_iff.mpr
  intro coeff zero
  let p : MvPolynomial (Fin 4) K := ∑ x, monomial (monomialIndexExponent x) (coeff x)
  have degree : p.degreeOf 0 < m := by
    have upper : p.degreeOf 0 ≤ m - 1 := by
      apply (degreeOf_sum_le 0 _ _).trans
      apply Finset.sup_le
      intro x _
      by_cases hc : coeff x = 0
      · simp only [hc, monomial_zero, degreeOf_zero, Nat.zero_le]
      · rw [degreeOf_monomial_eq _ _ hc, exponent_first]
        exact Nat.le_pred_of_lt x.1.isLt
    omega
  have relation : aeval f p = 0 := by
    unfold p
    rw [map_sum]
    simpa only [aeval_monomial, Algebra.smul_def, map_one, one_mul] using zero
  have hp := ker p degree relation
  intro x
  have hx := congrArg (fun p : MvPolynomial (Fin 4) K => p.coeff (monomialIndexExponent x)) hp
  simpa [p, coeff_sum, coeff_monomial, (monomialIndexExponent_injective m i).eq_iff] using hx

set_option maxHeartbeats 800000 in
/-- Bound the first-variable degree of a minimal relation by padding the
independent monomials with the determinant to a common degree. The count
takes place in the subalgebra containing the coordinates and the determinant. -/
theorem relationDegree_le_of_dimension_count {m j factor : ℕ}
    (a b c d : R) (det : a * d = b * c + 1)
    (p : Fin 4 → MvPolynomial (Fin 4) K) (degree : ∀ i, (p i).IsHomogeneous (2 * j))
    (A : Subalgebra K (MvPolynomial (Fin 4) K))
    (det_mem : X 0 * X 3 - X 1 * X 2 ∈ A) (p_mem : ∀ i, p i ∈ A)
    (dimension : ∀ N : ℕ,
      factor * Module.finrank K ↥(homogeneousSubmodule (Fin 4) K (2 * N) ⊓ A.toSubmodule) ≤
        (2 * N + 3).choose 3 + 3 * (N + 1))
    (ker : ∀ r : MvPolynomial (Fin 4) K, r.degreeOf 0 < m →
      aeval (fun i => aeval ![a, b, c, d] (p i)) r = 0 → r = 0) :
    factor * m ≤ (2 * j)^3 := by
  by_cases hzero : m = 0
  · simp [hzero]
  let spec := aeval (R := K) ![a, b, c, d]
  let Δ : MvPolynomial (Fin 4) K := X 0 * X 3 - X 1 * X 2
  have det_degree : Δ.IsHomogeneous 2 :=
    ((isHomogeneous_X K _).mul (isHomogeneous_X K _)).sub
      ((isHomogeneous_X K _).mul (isHomogeneous_X K _))
  have det_value : spec Δ = 1 := by
    simp [spec, Δ, det]
  apply degree_le_cube_of_dimension_count
  intro i
  let N := j * (m - 1 + i)
  let S := homogeneousSubmodule (Fin 4) K (2 * N) ⊓ A.toSubmodule
  let padded (x : MonomialIndex m i) : MvPolynomial (Fin 4) K :=
    let e := monomialIndexExponent x
    aeval p (monomial e (1 : K)) * Δ^(N - j * e.degree)
  have member (x : MonomialIndex m i) : padded x ∈ S := by
    let e := monomialIndexExponent x
    have bound : j * e.degree ≤ N := Nat.mul_le_mul_left j (monomialIndexExponent_degree x)
    have monomial_degree : (monomial e (1 : K)).IsHomogeneous e.degree :=
      isHomogeneous_monomial _ rfl
    refine ⟨?_, ?_⟩
    · change (aeval p (monomial e (1 : K)) * Δ^(N - j * e.degree)).IsHomogeneous (2 * N)
      convert (monomial_degree.aeval p degree).mul (det_degree.pow _) using 1
      rw [Nat.mul_assoc, ← Nat.mul_add, Nat.add_sub_of_le bound]
    · change aeval p (monomial e (1 : K)) * Δ^(N - j * e.degree) ∈ A
      rw [aeval_monomial]
      exact A.mul_mem (A.mul_mem (A.algebraMap_mem _) (A.prod_mem fun t _ => A.pow_mem (p_mem t) _))
        (A.pow_mem det_mem _)
  have specialized (x : MonomialIndex m i) :
      spec (padded x) =
        aeval (fun t => spec (p t)) (monomial (monomialIndexExponent x) (1 : K)) := by
    simp only [padded, map_mul, map_pow, det_value, one_pow, mul_one, comp_aeval_apply]
  have independent : LinearIndependent K (fun x : MonomialIndex m i => spec (padded x)) := by
    simp only [specialized]
    exact independent_monomials (Nat.pos_of_ne_zero hzero) _ ker
  let ins (x : MonomialIndex m i) : S := ⟨padded x, member x⟩
  have inside : LinearIndependent K ins :=
    LinearIndependent.of_comp (spec.toLinearMap.comp S.subtype) independent
  let : FiniteDimensional K (homogeneousSubmodule (Fin 4) K (2 * N)) :=
    (Submodule.fg_iff_finiteDimensional _).mp (homogeneousSubmodule_fg (Fin 4) K _)
  let : FiniteDimensional K S :=
    FiniteDimensional.of_injective (Submodule.inclusion inf_le_left)
      (Submodule.inclusion_injective inf_le_left)
  have lower := inside.fintype_card_le_finrank
  rw [monomialIndex_card] at lower
  have count := (Nat.mul_le_mul_left factor lower).trans (dimension N)
  simpa only [N, Nat.mul_assoc] using
    (Nat.mul_le_mul_left 6 count).trans (six_mul_dimensionBound_le_cube N)

end Undec.SingleConstraint
