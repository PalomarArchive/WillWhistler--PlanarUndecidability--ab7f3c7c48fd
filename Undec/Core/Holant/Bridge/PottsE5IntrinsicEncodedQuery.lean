module

public import Undec.Core.Holant.Bridge.PottsE5IntrinsicPublicRecovery

/-!
# Public finite-query reduction for the intrinsic E5 coefficient row

This packages the chromatic query and recovery machines with their
source-paid transcript bounds. Its source value is the intrinsic flow
coefficient row of the constructed radial maps. The radial coefficient
identity is a separate theorem obligation.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Reduction.Exact

set_option maxHeartbeats 1000000

/-- The exact intrinsic E5 coefficient row is reducible to proper
colouring counts under the official public encodings. -/
noncomputable def radialE5IntrinsicCoefficientEncodedFiniteQuery
    (q : ℕ) (hq : 4 ≤ q) (presentation : Presentation q) :
    EncodedFiniteQuery encodePlanarPottsInput (encodeList encodeRat)
      encodePlanarPottsInput encodeNat
      (radialE5IntrinsicCoefficientRow q) (planarQColouringCount q) where
  toFiniteQuery :=
    radialE5IntrinsicCoefficientFiniteQuery q hq presentation
  queriesPolynomialTime := by
    simpa only [radialE5IntrinsicCoefficientFiniteQuery]
      using radialE5FlatChromaticQueries_public_polytime
  recoveryPolynomialTime := by
    simpa only [radialE5IntrinsicCoefficientFiniteQuery]
      using radialE5FlatCoefficientRow_public_polytime q hq presentation
  queryLengthBound := by
    exact radialE5IntrinsicCoefficientFiniteQuery_queryLengthBound
      q hq presentation
  responseLengthBound := by
    exact radialE5IntrinsicCoefficientFiniteQuery_responseLengthBound
      q hq presentation

end Undec.Core.Holant.Bridge
