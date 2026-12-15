module

public import Undec.Core.Holant.Core.MonicPolynomialDigits
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Low-degree digits for the diagonal Tutte stretch

The diagonal series expansion groups original edge subsets by their
cardinality. Each group contributes a polynomial in `t - 1`; these
are the digits recovered from the stretched graph's diagonal Tutte
polynomial. This file proves their degree bound without assuming a
graph representation or a series-expansion theorem.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Polynomial

variable {E : Type*} [Fintype E]

/-- The contribution of `m - h`-edge subsets to the base-polynomial
digit at position `h`, expressed using the original rank function. -/
noncomputable def tutteDiagonalRankDigit
    (rank : Finset E → ℕ) (fullRank h : ℕ) : Polynomial ℤ := by
  classical
  exact ∑ A : Finset E,
    if Fintype.card E - A.card = h then
      (X - C 1) ^ (fullRank + A.card - 2 * rank A)
    else 0

/-- Each digit has degree at most twice the original edge count.
The bound does not need rank axioms; truncated subtraction only
decreases the displayed exponent. -/
theorem tutteDiagonalRankDigit_natDegree_le
    (rank : Finset E → ℕ) (fullRank h : ℕ)
    (hfull : fullRank ≤ Fintype.card E) :
    (tutteDiagonalRankDigit rank fullRank h).natDegree ≤
      2 * Fintype.card E := by
  classical
  unfold tutteDiagonalRankDigit
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro A _
  split_ifs
  · have hA : A.card ≤ Fintype.card E := by
      simpa using Finset.card_le_card (Finset.subset_univ A)
    calc
      (((X - C (1 : ℤ)) ^
          (fullRank + A.card - 2 * rank A)) : Polynomial ℤ).natDegree ≤
          (fullRank + A.card - 2 * rank A) *
            (X - C (1 : ℤ) : Polynomial ℤ).natDegree :=
        Polynomial.natDegree_pow_le
      _ = fullRank + A.card - 2 * rank A := by
        rw [Polynomial.natDegree_X_sub_C, mul_one]
      _ ≤ 2 * Fintype.card E := by omega
  · simp

/-- Any monic polynomial of degree greater than `2m` separates these
digits under repeated quotient and remainder. In E5 the base is
`1 + t + ⋯ + t^(2m+1)`. -/
theorem tutteDiagonalRankDigit_degree_lt_base
    (rank : Finset E → ℕ) (fullRank h : ℕ)
    (hfull : fullRank ≤ Fintype.card E)
    (base : Polynomial ℤ)
    (_hmonic : base.Monic)
    (hbase : 2 * Fintype.card E < base.natDegree) :
    (tutteDiagonalRankDigit rank fullRank h).degree < base.degree :=
  Polynomial.degree_lt_degree
    ((tutteDiagonalRankDigit_natDegree_le rank fullRank h hfull).trans_lt
      hbase)

/-- Shifting `t = 1 + s` exposes the original rank/size exponent as
a single monomial in `s`. The coefficient table of these shifted
digits is the information needed to evaluate the original Tutte
polynomial at the three-colouring point. -/
theorem tutteDiagonalRankDigit_shift
    (rank : Finset E → ℕ) (fullRank h : ℕ) :
    (tutteDiagonalRankDigit rank fullRank h).comp (X + C 1) =
      ∑ A : Finset E,
        if Fintype.card E - A.card = h then
          X ^ (fullRank + A.card - 2 * rank A)
        else 0 := by
  classical
  unfold tutteDiagonalRankDigit
  rw [Polynomial.sum_comp]
  apply Finset.sum_congr rfl
  intro A _
  split_ifs
  · simp [Polynomial.pow_comp]
  · simp

/-- A shifted digit coefficient counts precisely the original
subsets with the selected size and rank exponent. -/
theorem tutteDiagonalRankDigit_shift_coeff
    (rank : Finset E → ℕ) (fullRank h exponent : ℕ) :
    ((tutteDiagonalRankDigit rank fullRank h).comp
      (X + C 1)).coeff exponent =
      ∑ A : Finset E,
        if Fintype.card E - A.card = h ∧
            fullRank + A.card - 2 * rank A = exponent then
          (1 : ℤ)
        else 0 := by
  classical
  rw [tutteDiagonalRankDigit_shift]
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro A _
  by_cases hsize : Fintype.card E - A.card = h
  · simp [hsize, eq_comm]
  · simp [hsize]

end Undec.Core.Holant.Problem
