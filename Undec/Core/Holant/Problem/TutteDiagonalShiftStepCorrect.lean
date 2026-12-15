module

public import Undec.Core.Holant.Problem.TutteDiagonalShiftStepProgram
public import Mathlib.Tactic

/-!
# Polynomial meaning of one physical coefficient-shift step

The Horner client consumes high-to-low coefficients of `p(t)` while
maintaining an ascending vector for `p(1+s)`. Its checked standard-TM2
operation is exactly `A(s) ↦ c + (1+s)A(s)`.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Polynomial

/-- Ascending coefficient vector as an integer polynomial. -/
noncomputable def ascendingPolynomial : List ℤ → Polynomial ℤ
  | [] => 0
  | coefficient :: rest =>
      C coefficient + X * ascendingPolynomial rest

@[simp] theorem ascendingPolynomial_nil :
    ascendingPolynomial [] = 0 := rfl

@[simp] theorem ascendingPolynomial_cons
    (coefficient : ℤ) (rest : List ℤ) :
    ascendingPolynomial (coefficient :: rest) =
      C coefficient + X * ascendingPolynomial rest := rfl

theorem ascendingPolynomial_coeff_getD
    (values : List ℤ) (index : ℕ) :
    (ascendingPolynomial values).coeff index =
      values[index]?.getD 0 := by
  induction values generalizing index with
  | nil => simp
  | cons value rest ih =>
      cases index with
      | zero =>
          rw [ascendingPolynomial_cons, coeff_add,
            coeff_X_mul_zero]
          simp
      | succ index =>
          rw [ascendingPolynomial_cons, coeff_add,
            coeff_X_mul, coeff_C_succ, zero_add, ih]
          rfl

/-- The canonical low-to-high curve response reconstructs its exact
integer polynomial, including the zero polynomial. -/
theorem ascendingPolynomial_diagonalCurveCoefficients
    (polynomial : Polynomial ℤ) :
    ascendingPolynomial
      (diagonalCurveCoefficients polynomial) = polynomial := by
  apply Polynomial.ext
  intro index
  rw [ascendingPolynomial_coeff_getD]
  by_cases hindex : index < polynomial.natDegree + 1
  · have hlen : index <
        (diagonalCurveCoefficients polynomial).length := by
      simpa using hindex
    rw [List.getElem?_eq_getElem hlen, Option.getD_some,
      diagonalCurveCoefficients_getElem polynomial index hindex]
  · have hlen :
        (diagonalCurveCoefficients polynomial).length ≤ index := by
      simp only [diagonalCurveCoefficients_length]
      omega
    rw [List.getElem?_eq_none hlen]
    simp only [Option.getD_none]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem diagonalShiftStep_polynomial_correct
    (coefficient : ℤ) (ascending : List ℤ) :
    ascendingPolynomial (diagonalShiftStep coefficient ascending) =
      C coefficient + (X + C 1) *
        ascendingPolynomial ascending := by
  induction ascending generalizing coefficient with
  | nil =>
      simp
  | cons first rest ih =>
      rw [diagonalShiftStep_cons,
        ascendingPolynomial_cons,
        ascendingPolynomial_cons, ih]
      simp only [map_add, map_one]
      ring

/-- The polynomial identity for the actual standard-TM2 client. -/
theorem diagonalShiftStepProgram_polynomial_correct
    (coefficient : ℤ) (ascending : List ℤ) :
    ascendingPolynomial
        (diagonalShiftStepProgram.run (coefficient, ascending)) =
      C coefficient + (X + C 1) *
        ascendingPolynomial ascending := by
  rw [diagonalShiftStepProgram_run]
  exact diagonalShiftStep_polynomial_correct coefficient ascending

end Undec.Core.Holant.Problem
