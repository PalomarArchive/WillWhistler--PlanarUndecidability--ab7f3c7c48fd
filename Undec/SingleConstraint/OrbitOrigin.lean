module

public import Undec.Statement.Defs

/-! A homogeneous integral equation separates the orbit image from the origin. -/

@[expose] public section

namespace Undec.SingleConstraint

open MvPolynomial
open scoped BigOperators

variable {K : Type*} [Field K]
variable {σ τ : Type*} {d k : ℕ}

private theorem homogeneousComponent_aeval_mul_pow (hd : 0 < d)
    (y : σ → MvPolynomial τ K) (hy : ∀ i, (y i).IsHomogeneous d)
    (f : MvPolynomial τ K) (hf : f.IsHomogeneous (d * k))
    (l i : ℕ) (hi : i ≤ l) (p : MvPolynomial σ K) :
    homogeneousComponent (d * (k * l)) (aeval y p * f^i) =
      aeval y (homogeneousComponent (k * (l - i)) p) * f^i := by
  induction p using MvPolynomial.induction_on' with
  | monomial e c =>
      have hom : (monomial e c : MvPolynomial σ K).IsHomogeneous e.degree :=
        isHomogeneous_monomial _ rfl
      have homEval := (hom.aeval y hy).mul (hf.pow i)
      have degrees : d * (k * l) = d * e.degree + (d * k) * i ↔ e.degree = k * (l - i) := by
        rw [Nat.mul_assoc d k i, ← Nat.mul_add]
        have hsplit : k * l = k * (l - i) + k * i := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hi]
        constructor
        · intro equal
          have h := Nat.eq_of_mul_eq_mul_left hd equal
          omega
        · intro equal
          rw [equal, ← hsplit]
      rw [homogeneousComponent_of_mem homEval, homogeneousComponent_of_mem hom]
      by_cases he : e.degree = k * (l - i)
      · rw [ite_eq_left ((degrees).mpr he), ite_eq_left he.symm]
      · rw [ite_eq_right (fun h => he (degrees.mp h)), ite_eq_right (Ne.symm he), map_zero, zero_mul]
  | add x z hx hz =>
      rw [map_add, add_mul, map_add, hx, hz, map_add, map_add, add_mul]

/-- If an element of positive homogeneous degree is integral over
homogeneous generators and specializes to one, the specialized generators
satisfy a relation whose constant term is one. -/
theorem exists_originSeparating_relation (hd : 0 < d) (hk : 0 < k)
    (y : σ → MvPolynomial τ K) (hy : ∀ i, (y i).IsHomogeneous d)
    (f : MvPolynomial τ K) (hf : f.IsHomogeneous (d * k))
    (integral : (aeval (R := K) y).toRingHom.IsIntegralElem f)
    {S : Type*} [CommRing S] [Algebra K S]
    (specialize : MvPolynomial τ K →ₐ[K] S) (value_one : specialize f = 1) :
    ∃ relation : MvPolynomial σ K, relation.constantCoeff = 1 ∧
      aeval (fun i => specialize (y i)) relation = 0 := by
  classical
  obtain ⟨equation, monic, zero⟩ := integral
  let l := equation.natDegree
  have leading : equation.coeff l = 1 := monic
  have eqsum : (∑ i ∈ Finset.range l, aeval y (equation.coeff i) * f^i) + f^l = 0 := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at zero
    simpa only [l, leading, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_one, one_mul] using zero
  let part (i : ℕ) := homogeneousComponent (k * (l - i)) (equation.coeff i)
  have same : (∑ i ∈ Finset.range l, aeval y (part i) * f^i) + f^l = 0 := by
    have h := congrArg (homogeneousComponent (d * (k * l))) eqsum
    rw [map_add, map_zero, map_sum] at h
    have finalDegree : (f^l).IsHomogeneous (d * (k * l)) := by
      simpa only [Nat.mul_assoc] using hf.pow l
    rw [homogeneousComponent_eq_self finalDegree] at h
    have equal :
        (∑ i ∈ Finset.range l, homogeneousComponent (d * (k * l)) (aeval y (equation.coeff i) * f^i)) =
          ∑ i ∈ Finset.range l, aeval y (part i) * f^i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact homogeneousComponent_aeval_mul_pow hd y hy f hf l i
        (Nat.le_of_lt (Finset.mem_range.mp hi)) (equation.coeff i)
    rwa [equal] at h
  refine ⟨(∑ i ∈ Finset.range l, part i) + 1, ?_, ?_⟩
  · rw [map_add, map_one, map_sum, Finset.sum_eq_zero, zero_add]
    intro i hi
    have positive := Nat.mul_pos hk (Nat.sub_pos_of_lt (Finset.mem_range.mp hi))
    change (homogeneousComponent (k * (l - i)) (equation.coeff i)).constantCoeff = 0
    rw [constantCoeff_eq, coeff_homogeneousComponent, map_zero, ite_eq_right]
    exact (Nat.ne_of_gt positive).symm
  · rw [← comp_aeval y specialize, AlgHom.comp_apply, map_add, map_sum, map_one, map_add, map_sum, map_one]
    have h := congrArg specialize same
    simpa only [map_add, map_sum, map_mul, map_pow, value_one, one_pow, mul_one, map_zero] using h

end Undec.SingleConstraint
