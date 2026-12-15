module

public import Undec.Core.Holant.Bridge.PottsE5CanonicalCoefficientBridge
public import Undec.Core.Holant.Bridge.PottsE5ConditionalPaddedReduction

/-!
# Conditional public reduction for the canonical diagonal curve

The radial coefficient equation turns the actual E5 chromatic query
answers into a padded diagonal row. A costed trailing-zero scan then
returns the same canonical rational coefficient list used by the
proved diagonal-curve hardness source.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.Potts
open Undec.Core.Holant.Reduction.Exact
open Undec.Core.Holant.Complexity

set_option maxHeartbeats 1000000

/-- Exact finite-query reduction to proper planar colouring, conditional
only on the radial coefficient equation. -/
noncomputable def radialE5CanonicalDiagonalFiniteQuery
    (q : ℕ) (hq : 4 ≤ q) (presentation : Presentation q)
    (hRadial : RadialE5CoefficientEquation q) :
    FiniteQuery planarRationalDiagonalCurveCoefficients
      (planarQColouringCount q) where
  queries := radialE5FlatChromaticQueryProgram.run
  recover source answers :=
    trimRationalTrailingZerosProgram.run
      ((radialE5DiagonalChromaticProgram q presentation).run
        (source, answers))
  correct source := by
    have hraw := radialE5DiagonalChromaticProgram_correct
      q hq presentation source (hRadial source)
    change trimRationalTrailingZerosProgram.run
        ((radialE5DiagonalChromaticProgram q presentation).run
          (source,
            (radialE5FlatChromaticQueryProgram.run source).map
              (planarQColouringCount q))) = _
    rw [hraw]
    exact radialE5PaddedDiagonalCoefficients_trim q source

/-- Official encoded finite-query reduction from the canonical
diagonal coefficient oracle to planar `q`-colouring counts. -/
noncomputable def radialE5CanonicalDiagonalEncodedFiniteQuery
    (q : ℕ) (hq : 4 ≤ q) (presentation : Presentation q)
    (hRadial : RadialE5CoefficientEquation q) :
    EncodedFiniteQuery encodePlanarPottsInput (encodeList encodeRat)
      encodePlanarPottsInput encodeNat
      planarRationalDiagonalCurveCoefficients
      (planarQColouringCount q) where
  toFiniteQuery :=
    radialE5CanonicalDiagonalFiniteQuery q hq presentation hRadial
  queriesPolynomialTime := by
    simpa only [radialE5CanonicalDiagonalFiniteQuery]
      using radialE5FlatChromaticQueries_public_polytime
  recoveryPolynomialTime := by
    have hcomposed := TM2OutputSize.comp_polytime_witnesses
      (radialE5DiagonalChromatic_public_polytime q presentation)
      trimRationalTrailingZeros_public_polytime
    simpa only [radialE5CanonicalDiagonalFiniteQuery,
      Function.comp_def] using hcomposed
  queryLengthBound := by
    simpa only [radialE5CanonicalDiagonalFiniteQuery,
      radialE5IntrinsicCoefficientFiniteQuery] using
      radialE5IntrinsicCoefficientFiniteQuery_queryLengthBound
        q hq presentation
  responseLengthBound := by
    simpa only [radialE5CanonicalDiagonalFiniteQuery,
      radialE5IntrinsicCoefficientFiniteQuery] using
      radialE5IntrinsicCoefficientFiniteQuery_responseLengthBound
        q hq presentation

end Undec.Core.Holant.Bridge
