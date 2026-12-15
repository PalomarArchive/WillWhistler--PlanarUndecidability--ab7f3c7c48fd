module

public import Undec.Core.Holant.Problem.TutteDiagonalShiftFoldProgram
public import Undec.Core.Holant.Problem.TutteDiagonalMonicDivisionStepCorrect
public import Mathlib.Tactic

/-!
# Polynomial meaning of the physical Horner fold

The fold reads descending coefficients and carries an ascending
coefficient vector. Its polynomial invariant is substitution
`X ↦ X+1` applied to the input prefix, with a residual term for an
arbitrary initial state. The empty initial state gives the desired
shift of the entire polynomial.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Polynomial
open Undec.Core.Holant.Complexity.TM2ThreadedListFold

/-- General Horner invariant, including an arbitrary starting state. -/
theorem diagonalShiftFoldStateAfter_polynomial
    (descending initial : List ℤ) :
    ascendingPolynomial
        (stateAfter diagonalShiftFoldStepProgram.run initial descending) =
      (descendingPolynomial descending).comp (X + C 1) +
        (X + C 1) ^ descending.length *
          ascendingPolynomial initial := by
  induction descending generalizing initial with
  | nil =>
      simp [stateAfter]
  | cons coefficient rest ih =>
      have hstep :
          diagonalShiftFoldStepProgram.run (initial, coefficient) =
            diagonalShiftStep coefficient initial :=
        diagonalShiftFoldStepProgram_run initial coefficient
      have htail := ih
        (diagonalShiftFoldStepProgram.run (initial, coefficient))
      change
        ascendingPolynomial
          (stateAfter diagonalShiftFoldStepProgram.run
            (diagonalShiftFoldStepProgram.run
              (initial, coefficient)) rest) = _
      rw [htail, hstep,
        diagonalShiftStep_polynomial_correct]
      simp only [descendingPolynomial_cons, List.length_cons,
        add_comp, C_mul_comp, X_pow_comp]
      rw [pow_succ]
      ring

/-- The unguarded fold from the zero vector computes exactly
`p(1+X)`. -/
theorem diagonalShiftFoldStateAfter_zero_polynomial
    (descending : List ℤ) :
    ascendingPolynomial
        (stateAfter diagonalShiftFoldStepProgram.run [] descending) =
      (descendingPolynomial descending).comp (X + C 1) := by
  simpa using diagonalShiftFoldStateAfter_polynomial descending []

end Undec.Core.Holant.Problem
