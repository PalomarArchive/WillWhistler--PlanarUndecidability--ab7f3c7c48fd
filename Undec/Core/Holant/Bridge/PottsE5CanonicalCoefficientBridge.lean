module

public import Undec.Core.Holant.Problem.PlanarPottsRadialE5CanonicalCoefficientProgram
public import Undec.Core.Holant.Bridge.PottsE5ConditionalPaddedReduction
public import Undec.Core.Holant.Bridge.PottsDiagonalCurvePublicRecovery
public import Undec.Core.Holant.Bridge.ChallengeRationalListMachine
public import Undec.Core.Holant.Complexity.TM2.OutputSize

/-!
# From padded E5 coefficients to the public canonical diagonal curve

The radial interpolation row has length `2N+1`.  Its coefficient tail can be
removed by a costed framed rational-list machine.  The result is exactly the
canonical rational image of the signed integer diagonal-curve row.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

set_option maxHeartbeats 1000000

open Polynomial
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.Potts
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

private theorem rationalDiagonalCurveCoefficients_map_int
    (polynomial : Polynomial ℤ) :
    rationalDiagonalCurveCoefficients
        (polynomial.map (Int.castRingHom ℚ)) =
      (diagonalCurveCoefficients polynomial).map
        (fun coefficient : ℤ => (coefficient : ℚ)) := by
  have hdegree :
      (polynomial.map (Int.castRingHom ℚ)).natDegree =
        polynomial.natDegree := by
    by_cases hzero : polynomial = 0
    · subst polynomial
      simp
    · apply Polynomial.natDegree_map_of_leadingCoeff_ne_zero
      change ((polynomial.leadingCoeff : ℤ) : ℚ) ≠ 0
      exact_mod_cast (Polynomial.leadingCoeff_ne_zero.mpr hzero)
  unfold rationalDiagonalCurveCoefficients diagonalCurveCoefficients
  rw [hdegree]
  simp only [List.map_ofFn, Polynomial.coeff_map]
  rfl

/-- Trimming the exact `2N+1` E5 row returns the public canonical rational
diagonal curve coefficient answer. -/
theorem radialE5PaddedDiagonalCoefficients_trim
    (q : ℕ) (source : PlanarPottsInput) :
    trimRationalTrailingZerosProgram.run
        (radialE5PaddedDiagonalCoefficients q source) =
      planarRationalDiagonalCurveCoefficients source := by
  let polynomial :=
    (planarPottsDiagonalRankPolynomial source).map
      (Int.castRingHom ℚ)
  have hdegree : polynomial.natDegree + 1 ≤
      (radialE5DiagonalNodes q source.val.edgeCount).length := by
    have hbound : polynomial.natDegree ≤
        2 * source.val.edgeCount :=
      radialE5PublicDiagonal_natDegree_le source
    rw [radialE5DiagonalNodes_length]
    omega
  change trimRationalTrailingZerosProgram.run
      (List.ofFn (fun index : Fin
        (radialE5DiagonalNodes q source.val.edgeCount).length =>
          polynomial.coeff index.val)) =
      planarRationalDiagonalCurveCoefficients source
  rw [trimRationalTrailingZerosProgram_coefficients
    polynomial _ hdegree]
  exact rationalDiagonalCurveCoefficients_map_int
    (planarPottsDiagonalRankPolynomial source)

/-- The canonicalization is polynomial-time under the public bracketed
rational-list encoding, including the cost of both framing adapters. -/
theorem trimRationalTrailingZeros_public_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodeList encodeRat) (encodeList encodeRat)
      trimRationalTrailingZerosProgram.run) := by
  have hfirst := statementRationalListToCanonicalPolytime
  have hmiddle := trimRationalTrailingZerosProgram.polytime
  have hlast := canonicalRationalListToStatementPolytime
  have hcomposed := TM2OutputSize.comp_polytime_witnesses
    hfirst hmiddle
  have hfinal := TM2OutputSize.comp_polytime_witnesses
    hcomposed hlast
  simpa only [Function.comp_def, id_eq] using hfinal

end Undec.Core.Holant.Bridge
