module

public import Undec.Core.Holant.Problem.TutteDiagonalRankDigits

/-!
# Regrouping the diagonal series-stretch subset formula

The graph-theoretic series rank lemma is separate: when every original
edge is replaced by a path, a selected stretched-edge set has a cycle
only through original edges whose entire path is selected. Once that
lemma supplies the displayed subset formula for the stretched Tutte
polynomial, this file groups its terms into the low-degree rank digits
used by monic polynomial recovery. It does not construct a graph writer
or assert the series rank lemma.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Polynomial
open Undec.Core.Holant.Core

variable {E : Type*} [Fintype E]

/-- The polynomial on the right side of the diagonal series-stretch
identity. In its intended application, `base = 1 + X + ⋯ + X^(r-1)`
and `rank` is the original graph's graphic rank. -/
noncomputable def tutteDiagonalStretchRankSum
    (rank : Finset E → ℕ) (fullRank : ℕ)
    (base : Polynomial ℤ) : Polynomial ℤ := by
  classical
  exact ∑ A : Finset E,
    (X - C 1) ^ (fullRank + A.card - 2 * rank A) *
      base ^ (Fintype.card E - A.card)

/-- The series-stretch subset expression is exactly the polynomial
whose coefficient at each power of `base` is the corresponding rank
digit. This algebraic reindexing applies to loops and bridges too;
the rank function need only be supplied as data. -/
theorem tutteDiagonalStretchRankSum_eq_digitSum
    (rank : Finset E → ℕ) (fullRank : ℕ)
    (base : Polynomial ℤ) :
    tutteDiagonalStretchRankSum rank fullRank base =
      ∑ h ∈ Finset.range (Fintype.card E + 1),
        tutteDiagonalRankDigit rank fullRank h * base ^ h := by
  classical
  unfold tutteDiagonalStretchRankSum tutteDiagonalRankDigit
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A _
  have hA : Fintype.card E - A.card ∈
      Finset.range (Fintype.card E + 1) := by
    simp only [Finset.mem_range]
    omega
  simp [hA]

/-- Interface for the future graph-level series-stretch theorem:
an exact subset identity immediately gives the rank-digit expansion.
The hypothesis is intentionally the missing semantic identity, not
an oracle or an opaque hardness assertion. -/
theorem stretchedDiagonal_eq_digitSum_of_subsetIdentity
    (rank : Finset E → ℕ) (fullRank : ℕ)
    (base stretchedDiagonal : Polynomial ℤ)
    (hsubset : stretchedDiagonal =
      tutteDiagonalStretchRankSum rank fullRank base) :
    stretchedDiagonal =
      ∑ h ∈ Finset.range (Fintype.card E + 1),
        tutteDiagonalRankDigit rank fullRank h * base ^ h := by
  exact hsubset.trans
    (tutteDiagonalStretchRankSum_eq_digitSum rank fullRank base)

/-- Consecutive rank digits beginning at the supplied offset. -/
noncomputable def tutteDiagonalRankDigitListFrom
    (rank : Finset E → ℕ) (fullRank offset : ℕ) :
    ℕ → List (Polynomial ℤ)
  | 0 => []
  | count + 1 =>
      tutteDiagonalRankDigit rank fullRank offset ::
        tutteDiagonalRankDigitListFrom rank fullRank
          (offset + 1) count

theorem tutteDiagonalRankDigitListFrom_length
    (rank : Finset E → ℕ) (fullRank offset count : ℕ) :
    (tutteDiagonalRankDigitListFrom rank fullRank offset count).length =
      count := by
  induction count generalizing offset with
  | zero => rfl
  | succ count ih =>
      simp [tutteDiagonalRankDigitListFrom, ih]

/-- Horner evaluation of the digit list is its ordinary polynomial
expansion in the supplied base. -/
theorem tutteDiagonalRankDigitListFrom_value
    (rank : Finset E → ℕ) (fullRank offset count : ℕ)
    (base : Polynomial ℤ) :
    monicPolynomialDigitValue base
      (tutteDiagonalRankDigitListFrom rank fullRank offset count) =
      ∑ i ∈ Finset.range count,
        tutteDiagonalRankDigit rank fullRank (offset + i) * base ^ i := by
  induction count generalizing offset with
  | zero =>
      simp [tutteDiagonalRankDigitListFrom,
        monicPolynomialDigitValue]
  | succ count ih =>
      rw [Finset.sum_range_succ']
      simp only [tutteDiagonalRankDigitListFrom,
        monicPolynomialDigitValue]
      rw [ih (offset + 1), Finset.mul_sum]
      simp only [Nat.add_zero, pow_zero, mul_one]
      rw [add_comm]
      refine congrArg
        (fun z : Polynomial ℤ =>
          z + tutteDiagonalRankDigit rank fullRank offset) ?_
      apply Finset.sum_congr rfl
      intro i _
      simp only [Nat.add_assoc, pow_succ]
      ring_nf

/-- Every rank digit in the list is below a base of degree exceeding
twice the original edge count. -/
theorem tutteDiagonalRankDigitListFrom_degree_lt
    (rank : Finset E → ℕ) (fullRank offset count : ℕ)
    (hfull : fullRank ≤ Fintype.card E)
    (base : Polynomial ℤ)
    (hmonic : base.Monic)
    (hbase : 2 * Fintype.card E < base.natDegree) :
    ∀ digit ∈ tutteDiagonalRankDigitListFrom rank fullRank
      offset count, digit.degree < base.degree := by
  induction count generalizing offset with
  | zero => simp [tutteDiagonalRankDigitListFrom]
  | succ count ih =>
      intro digit hdigit
      simp only [tutteDiagonalRankDigitListFrom,
        List.mem_cons] at hdigit
      rcases hdigit with rfl | hrest
      · exact tutteDiagonalRankDigit_degree_lt_base rank fullRank offset
          hfull base hmonic hbase
      · exact ih (offset + 1) digit hrest

/-- Once the graph-level subset identity is supplied, repeated monic
division recovers every original rank digit exactly. The final graph
construction and its cost are separate obligations. -/
theorem stretchedDiagonal_recover_rankDigits_of_subsetIdentity
    (rank : Finset E → ℕ) (fullRank : ℕ)
    (hfull : fullRank ≤ Fintype.card E)
    (base stretchedDiagonal : Polynomial ℤ)
    (hmonic : base.Monic)
    (hbase : 2 * Fintype.card E < base.natDegree)
    (hsubset : stretchedDiagonal =
      tutteDiagonalStretchRankSum rank fullRank base) :
    monicPolynomialDigits base (Fintype.card E + 1)
      stretchedDiagonal =
      tutteDiagonalRankDigitListFrom rank fullRank 0
        (Fintype.card E + 1) := by
  let digits := tutteDiagonalRankDigitListFrom rank fullRank 0
    (Fintype.card E + 1)
  have hdigits :
      monicPolynomialDigitValue base digits =
        ∑ h ∈ Finset.range (Fintype.card E + 1),
          tutteDiagonalRankDigit rank fullRank h * base ^ h := by
    simpa [digits] using
      tutteDiagonalRankDigitListFrom_value rank fullRank 0
        (Fintype.card E + 1) base
  have hvalue :
      stretchedDiagonal = monicPolynomialDigitValue base digits := by
    exact hsubset.trans
      ((tutteDiagonalStretchRankSum_eq_digitSum rank fullRank base).trans
        hdigits.symm)
  have hlength : digits.length = Fintype.card E + 1 := by
    exact tutteDiagonalRankDigitListFrom_length rank fullRank 0
      (Fintype.card E + 1)
  calc
    monicPolynomialDigits base (Fintype.card E + 1)
        stretchedDiagonal =
      monicPolynomialDigits base digits.length
        (monicPolynomialDigitValue base digits) := by
          rw [hvalue, hlength]
    _ = digits := monicPolynomialDigits_value base digits hmonic
      (tutteDiagonalRankDigitListFrom_degree_lt rank fullRank 0
        (Fintype.card E + 1) hfull base hmonic hbase)
    _ = tutteDiagonalRankDigitListFrom rank fullRank 0
          (Fintype.card E + 1) := rfl

end Undec.Core.Holant.Problem
