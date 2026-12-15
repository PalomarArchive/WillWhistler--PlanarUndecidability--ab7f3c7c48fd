module

public import Undec.Core.Holant.Bridge.PottsE5FlatChromaticRows
public import Undec.Core.Holant.Problem.PlanarPottsRadialE5FlatQueryBound
public import Undec.Core.Holant.Problem.PlanarPottsQColouringAnswerBound
public import Undec.Core.Holant.Reduction.EncodedFiniteQuery

/-!
# E5 intrinsic coefficient as a finite chromatic query

This reduction computes the selected flow-support coefficient row of
the physical red-subdivided radial maps. Its source value is defined
from those maps directly. A separate radial identity is required to
identify this row with diagonal Tutte samples.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.Potts
open Undec.Core.Holant.Reduction.Exact

/-- The selected intrinsic flow coefficients at widths `1,...,2N+1`
of the certified red-subdivided radial maps. -/
noncomputable def radialE5IntrinsicCoefficientRow
    (q : ℕ) (source : PlanarPottsInput) : List ℚ :=
  (List.range (2 * source.val.edgeCount + 1)).map
    (fun predecessor =>
      ((flowSupportPolynomial (q : ℤ)
        (planarPottsEdgeRepresentatives
          (radialSourceE5Input source
            (predecessor + 1) (Nat.succ_pos _)).val)
        (planarPottsSubsetGraphicRank
          (radialSourceE5Input source
            (predecessor + 1) (Nat.succ_pos _)))).coeff
          (pottsE5FlowTargetDegree (predecessor + 1)
            source.val.edgeCount) : ℚ))

/-- Exact semantic reduction of the intrinsic coefficient row to
proper `q`-colouring counts on certified plane-map queries. -/
noncomputable def radialE5IntrinsicCoefficientFiniteQuery
    (q : ℕ) (hq : 4 ≤ q) (presentation : Presentation q) :
    FiniteQuery (radialE5IntrinsicCoefficientRow q)
      (planarQColouringCount q) where
  queries := radialE5FlatChromaticQueryProgram.run
  recover source answers :=
    (radialE5FlatCoefficientRowProgram q presentation).run
      (source, answers)
  correct source := by
    exact radialE5FlatCoefficientRowProgram_correct
      q hq presentation source

/-- The finite-query object's actual public query list has one
polynomial bound in the official source word. -/
theorem radialE5IntrinsicCoefficientFiniteQuery_queryLengthBound
    (q : ℕ) (hq : 4 ≤ q) (presentation : Presentation q) :
    ∃ bound : Polynomial ℕ,
      ∀ source : PlanarPottsInput,
        (encodeList encodePlanarPottsInput
          ((radialE5IntrinsicCoefficientFiniteQuery
            q hq presentation).queries source)).length ≤
          bound.eval (encodePlanarPottsInput source).length := by
  obtain ⟨bound, hbound⟩ :=
    radialE5FlatChromaticQuery_publicPolynomialBound
  refine ⟨bound, ?_⟩
  intro source
  simpa only [radialE5IntrinsicCoefficientFiniteQuery,
    radialE5FlatChromaticQueryProgram_run] using hbound source

/-- Genuine fixed-colour answers to those queries have a polynomial
public transcript bound, derived from the query-word bound. -/
theorem radialE5IntrinsicCoefficientFiniteQuery_responseLengthBound
    (q : ℕ) (hq : 4 ≤ q) (presentation : Presentation q) :
    ∃ bound : Polynomial ℕ,
      ∀ source : PlanarPottsInput,
        (encodeList encodeNat
          (((radialE5IntrinsicCoefficientFiniteQuery
            q hq presentation).queries source).map
              (planarQColouringCount q))).length ≤
          bound.eval (encodePlanarPottsInput source).length := by
  obtain ⟨bound, hbound⟩ :=
    radialE5IntrinsicCoefficientFiniteQuery_queryLengthBound
      q hq presentation
  refine ⟨Polynomial.C (q + 2) * bound, ?_⟩
  intro source
  let queries := (radialE5IntrinsicCoefficientFiniteQuery
    q hq presentation).queries source
  have hresponse :=
    planarQColouringCount_responseList_length_le_queryList q queries
  have hqueries := hbound source
  calc
    (encodeList encodeNat
        (queries.map (planarQColouringCount q))).length ≤
      (q + 2) *
        (encodeList encodePlanarPottsInput queries).length := hresponse
    _ ≤ (q + 2) *
        bound.eval (encodePlanarPottsInput source).length :=
          Nat.mul_le_mul_left _ hqueries
    _ = (Polynomial.C (q + 2) * bound).eval
        (encodePlanarPottsInput source).length := by simp

end Undec.Core.Holant.Bridge
