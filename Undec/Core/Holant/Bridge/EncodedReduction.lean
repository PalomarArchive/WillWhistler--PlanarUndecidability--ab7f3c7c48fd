module

public import Undec.Core.Holant.Reduction.EncodedFiniteQuery
public import Undec.Core.Holant.Bridge.ChallengeReduction
public import Undec.Core.Holant.Problem.PlanarPottsAnchor

/-!
# Challenge and Potts reductions in the generic encoded currency

These adapters keep the existing challenge and named-source statements
unchanged. The general encoded interface can now express a reduction whose
source is a planar Potts code and whose target is a planar Holant code.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Reduction.Exact

/-- Embed a challenge-target reduction in the general encoded currency. -/
def PlanarFiniteQuery.toEncodedFiniteQuery {d : ℕ}
    {P : Presentation d} {source : List Bool → ℕ}
    (reduction : PlanarFiniteQuery P source) :
    EncodedFiniteQuery encodeBits encodeNat
      (encodePlaneInput P) (encodeValue P)
      source (planarHolantTarget P) where
  toFiniteQuery := reduction.toFiniteQuery
  queriesPolynomialTime := reduction.queriesPolynomialTime
  recoveryPolynomialTime := reduction.recoveryPolynomialTime
  queryLengthBound := reduction.queryLengthBound
  responseLengthBound :=
    P.responseLengthBound_of_queryLengthBound
      reduction.queries reduction.queryLengthBound

/-- Recover the challenge-target reduction type after generic composition. -/
def EncodedFiniteQuery.toPlanarFiniteQuery {d : ℕ}
    {P : Presentation d} {source : List Bool → ℕ}
    (reduction : EncodedFiniteQuery encodeBits encodeNat
      (encodePlaneInput P) (encodeValue P)
      source (planarHolantTarget P)) :
    PlanarFiniteQuery P source where
  toFiniteQuery := reduction.toFiniteQuery
  queriesPolynomialTime := reduction.queriesPolynomialTime
  recoveryPolynomialTime := reduction.recoveryPolynomialTime
  queryLengthBound := reduction.queryLengthBound

end Undec.Core.Holant.Bridge

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Reduction.Exact

/-- Embed a named planar Potts reduction in the general encoded currency. -/
def PlanarPottsFiniteQuery.toEncodedFiniteQuery
    {source : List Bool → ℕ}
    (reduction : PlanarPottsFiniteQuery source) :
    EncodedFiniteQuery encodeBits encodeNat
      encodePlanarPottsInput encodeNat
      source planarThreeColouringCount where
  toFiniteQuery := reduction.toFiniteQuery
  queriesPolynomialTime := reduction.queriesPolynomialTime
  recoveryPolynomialTime := reduction.recoveryPolynomialTime
  queryLengthBound := reduction.queryLengthBound
  responseLengthBound := reduction.responseLengthBound

end Undec.Core.Holant.Problem
