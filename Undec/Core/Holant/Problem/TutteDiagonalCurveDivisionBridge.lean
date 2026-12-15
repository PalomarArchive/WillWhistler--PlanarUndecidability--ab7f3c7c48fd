module

public import Undec.Core.Holant.Problem.TutteDiagonalMonicDivisionSize
public import Undec.Core.Holant.Problem.TutteDiagonalShiftStepCorrect

/-!
# Feeding a canonical curve answer to the physical division machine

The oracle exposes coefficients from low to high, while the division
program consumes them from high to low. List reversal gives exactly the
polynomial required by monic division, including leading-zero vectors.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem
open Polynomial

/-- Reversing a low-to-high coefficient vector gives the same integer
polynomial under the descending interpretation. -/
theorem descendingPolynomial_reverse_eq_ascendingPolynomial
    (values : List ℤ) :
    descendingPolynomial values.reverse =
      ascendingPolynomial values := by
  induction values with
  | nil => simp
  | cons coefficient rest ih =>
      rw [List.reverse_cons, descendingPolynomial_append]
      simp only [List.length_singleton, pow_one,
        descendingPolynomial_cons, descendingPolynomial_nil,
        List.length_nil, pow_zero, mul_one, add_zero,
        ascendingPolynomial_cons]
      rw [ih]
      ring

/-- The actual costed division program accepts the canonical curve
answer after reversal. It returns a descending quotient vector and a
remainder whose reversal is a low-to-high coefficient vector. -/
theorem diagonalMonicDivideProgram_curveCoefficients
    (k : ℕ) (polynomial : Polynomial ℤ) :
    descendingPolynomial
        (diagonalMonicDivideProgram.run
          (k, (diagonalCurveCoefficients polynomial).reverse)).1 =
        polynomial /ₘ diagonalSeriesBase k ∧
      ascendingPolynomial
        (diagonalMonicDivideProgram.run
          (k, (diagonalCurveCoefficients polynomial).reverse)).2.reverse =
        polynomial %ₘ diagonalSeriesBase k := by
  obtain ⟨hq, hr⟩ := diagonalMonicDivideProgram_polynomial_correct
    k (diagonalCurveCoefficients polynomial).reverse
  rw [descendingPolynomial_reverse_eq_ascendingPolynomial,
    ascendingPolynomial_diagonalCurveCoefficients] at hq hr
  constructor
  · exact hq
  · rw [← descendingPolynomial_reverse_eq_ascendingPolynomial,
      List.reverse_reverse]
    exact hr
end Undec.Core.Holant.Problem
