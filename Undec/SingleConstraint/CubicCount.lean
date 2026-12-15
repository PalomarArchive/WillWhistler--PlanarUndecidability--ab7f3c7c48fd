module

public import Undec.Statement.Defs

/-! Homogeneous dimension estimates for the cubic invariant bound. -/

@[expose] public section

namespace Undec.SingleConstraint

open MvPolynomial

private theorem six_choose_three (i : ℕ) :
    6 * Nat.choose (i + 3) 3 = (i + 1) * (i + 2) * (i + 3) := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := i + 3) (k := 3) (by omega)
  rw [Nat.add_sub_cancel_right] at h
  have three : Nat.factorial 3 = 6 := by decide
  rw [three] at h
  rw [show i + 3 = (i + 2) + 1 from rfl, Nat.factorial_succ,
    show i + 2 = (i + 1) + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ] at h
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos i)
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h

/-- The monomials of degree `n` in four variables bound the dimension
of the degree-`n` homogeneous subspace. -/
theorem finrank_fourVariableHomogeneous_le (K : Type*) [Field K] (n : ℕ) :
    Module.finrank K (homogeneousSubmodule (Fin 4) K n) ≤ (n + 3).choose 3 := by
  classical
  let exponents := (Finset.univ : Finset (Fin 4)).finsuppAntidiag n
  let monomials (e : ↥exponents) : MvPolynomial (Fin 4) K := monomial e.val 1
  have exponent_mem (e : Fin 4 →₀ ℕ) : e ∈ exponents ↔ e.degree = n := by
    simp [exponents, Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  have span_eq : Submodule.span K (Set.range monomials) = homogeneousSubmodule (Fin 4) K n := by
    rw [homogeneousSubmodule_eq_finsupp_supported, AddMonoidAlgebra.supported_eq_span_single]
    congr 1
    ext p
    constructor
    · rintro ⟨e, rfl⟩
      exact ⟨e.val, (exponent_mem _).mp e.property, rfl⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨⟨e, (exponent_mem _).mpr he⟩, rfl⟩
  have card : Fintype.card ↥exponents = (n + 3).choose 3 := by
    simp only [exponents, Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_choose,
      Finset.card_univ, Fintype.card_fin, show 4 + n - 1 = n + 3 by omega]
    exact Nat.choose_symm_add (a := n) (b := 3)
  rw [← span_eq, ← card]
  exact finrank_range_le_card (R := K) monomials

/-- The lower-order correction in the fixed-subspace count is absorbed
by a constant shift of the cubic dimension estimate. -/
theorem six_mul_dimensionBound_le_cube (N : ℕ) :
    6 * ((2 * N + 3).choose 3 + 3 * (N + 1)) ≤ (2 * N + 4)^3 := by
  rw [Nat.mul_add, six_choose_three]
  calc
    _ ≤ (2 * N + 1) * (2 * N + 2) * (2 * N + 3) + 6 * (3 * (N + 1)) +
        (24 * N^2 + 56 * N + 40) := Nat.le_add_right _ _
    _ = _ := by ring

private theorem occupation_lower (i : ℕ) :
    i ^ 3 ≤ (i + 1) * (i + 2) * (i + 3) := by
  rw [show i ^ 3 = i * i * i by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)

/-- Comparing the leading terms of the dimension bounds gives the cubic
degree bound, including the factor gained by restricting to invariants.
A sufficiently large explicit auxiliary degree suffices. -/
theorem degree_le_cube_of_dimension_count {m degree factor : ℕ}
    (bound : ∀ i : ℕ,
      6 * (factor * (m * (i + 3).choose 3)) ≤ (degree * (m - 1 + i) + 4)^3) :
    factor * m ≤ degree ^ 3 := by
  let constant := degree * (m - 1) + 4
  let lower := 3 * degree^2 * constant + 3 * degree * constant^2 + constant^3
  let i := lower + 1
  have hi : 1 ≤ i := Nat.le_add_left 1 lower
  have h := bound i
  rw [show 6 * (factor * (m * (i + 3).choose 3)) =
    (factor * m) * (6 * (i + 3).choose 3) by ring, six_choose_three] at h
  have input : (factor * m) * i^3 ≤ (factor * m) * ((i + 1) * (i + 2) * (i + 3)) :=
    Nat.mul_le_mul_left _ (occupation_lower i)
  have expansion : (degree * (m - 1 + i) + 4)^3 =
      degree^3 * i^3 + (3 * degree^2 * constant * i^2 + 3 * degree * constant^2 * i + constant^3) := by
    dsimp [constant]
    ring
  have iBound : i ≤ i^2 := by
    simpa only [one_mul, pow_two] using Nat.mul_le_mul_right i hi
  have square : 1 ≤ i^2 := hi.trans iBound
  have lowerBound :
      3 * degree^2 * constant * i^2 + 3 * degree * constant^2 * i + constant^3 ≤ lower * i^2 := by
    dsimp [lower]
    rw [Nat.add_mul, Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ iBound) _)
      (by simpa only [mul_one] using Nat.mul_le_mul_left (constant^3) square)
  have smaller : lower * i^2 < i^3 := by
    have nz : 0 < i^2 := by omega
    have hh := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self lower) nz
    change lower * i^2 < i * i^2 at hh
    simpa only [pow_succ, mul_comm] using hh
  by_contra! larger
  have grew : (degree^3 + 1) * i^3 ≤ (factor * m) * i^3 := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, one_mul] at grew
  rw [expansion] at h
  omega

end Undec.SingleConstraint
