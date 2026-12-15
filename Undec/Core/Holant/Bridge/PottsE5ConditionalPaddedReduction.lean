module

public import Undec.Core.Holant.Bridge.PottsE5DiagonalPublicRecovery
public import Undec.Core.Holant.Bridge.PottsE5IntrinsicEncodedQuery

/-!
# Conditional encoded reduction for the padded diagonal curve

The exact radial coefficient equation is the sole mathematical premise.
With it, the already constructed chromatic queries and recovery machine
form a public finite-query reduction for the fixed-length diagonal
coefficient row. Canonical row trimming is a separate operation.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.Potts
open Undec.Core.Holant.Reduction.Exact

/-- The `2N+1` ascending rational coefficients of the public diagonal
rank polynomial, with trailing zero positions retained. -/
noncomputable def radialE5PaddedDiagonalCoefficients
    (q : ℕ) (source : PlanarPottsInput) : List ℚ :=
  List.ofFn (fun index : Fin
      (radialE5DiagonalNodes q source.val.edgeCount).length =>
    ((planarPottsDiagonalRankPolynomial source).map
      (Int.castRingHom ℚ)).coeff index.val)

/-- The exact radial identity required to interpret the intrinsic flow
coefficient row as diagonal Tutte samples at a fixed colour count. -/
def RadialE5CoefficientEquation (q : ℕ) : Prop :=
  ∀ source : PlanarPottsInput,
    radialE5IntrinsicCoefficientRow q source =
      (List.range (2 * source.val.edgeCount + 1)).map
        (fun predecessor =>
          ((q : ℚ) - 1) ^
            ((predecessor + 1) *
              (source.val.vertexCount -
                planarPottsSubsetGraphicRank source
                  (planarPottsEdgeRepresentatives source.val))) *
            ((planarPottsDiagonalRankPolynomial source).map
              (Int.castRingHom ℚ)).eval
                (radialE5DiagonalNode q (predecessor + 1)))

/-- Semantic finite-query reduction from the padded diagonal row to
proper planar colourings under the radial identity. -/
noncomputable def radialE5PaddedDiagonalFiniteQuery
    (q : ℕ) (hq : 4 ≤ q) (presentation : Presentation q)
    (hRadial : RadialE5CoefficientEquation q) :
    FiniteQuery (radialE5PaddedDiagonalCoefficients q)
      (planarQColouringCount q) where
  queries := radialE5FlatChromaticQueryProgram.run
  recover source answers :=
    (radialE5DiagonalChromaticProgram q presentation).run
      (source, answers)
  correct source := by
    exact
      radialE5DiagonalChromaticProgram_correct
        q hq presentation source (hRadial source)

/-- Public standard-TM2 reduction to proper planar `q`-colourings.
Both query and answer transcript bounds come from the intrinsic row
reduction, while recovery uses the composed diagonal machine. -/
noncomputable def radialE5PaddedDiagonalEncodedFiniteQuery
    (q : ℕ) (hq : 4 ≤ q) (presentation : Presentation q)
    (hRadial : RadialE5CoefficientEquation q) :
    EncodedFiniteQuery encodePlanarPottsInput (encodeList encodeRat)
      encodePlanarPottsInput encodeNat
      (radialE5PaddedDiagonalCoefficients q)
      (planarQColouringCount q) where
  toFiniteQuery :=
    radialE5PaddedDiagonalFiniteQuery q hq presentation hRadial
  queriesPolynomialTime := by
    simpa only [radialE5PaddedDiagonalFiniteQuery]
      using radialE5FlatChromaticQueries_public_polytime
  recoveryPolynomialTime := by
    simpa only [radialE5PaddedDiagonalFiniteQuery]
      using radialE5DiagonalChromatic_public_polytime q presentation
  queryLengthBound := by
    simpa only [radialE5PaddedDiagonalFiniteQuery,
      radialE5IntrinsicCoefficientFiniteQuery] using
      radialE5IntrinsicCoefficientFiniteQuery_queryLengthBound
        q hq presentation
  responseLengthBound := by
    simpa only [radialE5PaddedDiagonalFiniteQuery,
      radialE5IntrinsicCoefficientFiniteQuery] using
      radialE5IntrinsicCoefficientFiniteQuery_responseLengthBound
        q hq presentation

end Undec.Core.Holant.Bridge
