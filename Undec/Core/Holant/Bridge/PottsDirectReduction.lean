module

public import Undec.Core.Holant.Bridge.PottsDirectResponseSize
public import Undec.Core.Holant.Bridge.PottsEncodedComposition

/-!
# One-query direct Potts reduction

The finite-query equation is exact over the fixed rational palette. Query
length and answer length have explicit public-word polynomial bounds, and
recovery has a standard polynomial-time machine. The query constructor's
machine certificate is the sole remaining input to the encoded reduction.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Reduction.Exact

/-- The map expands to one planar fixed-palette Holant query. Its exact
rational answer is the required natural count. -/
noncomputable def pottsDirectFiniteQuery :
    FiniteQuery planarThreeColouringCount
      (planarHolantTarget Potts.rationalPottsPresentation) where
  queries input := [Potts.dartExpansionPlaneInput input]
  recover _ answers := (answers[0]?.getD (0 : ℚ)).num.toNat
  correct input := by
    change ((holant Potts.rationalPottsPresentation.palette
      (Potts.dartExpansionPlaneInput input).val).num.toNat) =
        planarThreeColouringCount input
    rw [Potts.holant_dartExpansion_rational]
    simp

/-- Even after the singleton-list frame, the public query word has an
explicit quadratic bound in the encoded source map. -/
theorem pottsDirect_query_polynomialBound :
    ∃ bound : Polynomial ℕ, ∀ input : PlanarPottsInput,
      (encodeList (encodePlaneInput Potts.rationalPottsPresentation)
        [Potts.dartExpansionPlaneInput input]).length ≤
        bound.eval (encodePlanarPottsInput input).length := by
  refine ⟨Polynomial.C 3 + Polynomial.C 18 *
    (Polynomial.X + Polynomial.C 1) ^ 2, ?_⟩
  intro input
  have hquery := Potts.encode_dartExpansionPlaneInput_length_le_source input
  rw [encodeList_length_cons, encodeList_length]
  simp only [List.map_nil, List.sum_nil]
  simp only [Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  nlinarith

/-- The precise public query-machine type needed to close the direct
encoded reduction. -/
def PottsDirectQueryMachine : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime
    encodePlanarPottsInput
    (encodeList (encodePlaneInput Potts.rationalPottsPresentation))
    (fun input : PlanarPottsInput =>
      [Potts.dartExpansionPlaneInput input]))

/-- All remaining encoded-reduction fields are already certified. -/
noncomputable def pottsDirectEncoded
    (queryMachine : PottsDirectQueryMachine) :
    EncodedFiniteQuery
      encodePlanarPottsInput encodeNat
      (encodePlaneInput Potts.rationalPottsPresentation)
      (encodeValue Potts.rationalPottsPresentation)
      planarThreeColouringCount
      (planarHolantTarget Potts.rationalPottsPresentation) where
  toFiniteQuery := pottsDirectFiniteQuery
  queriesPolynomialTime := queryMachine
  recoveryPolynomialTime := by
    exact pottsDirectRecovery_public_polytime
  queryLengthBound := by
    simpa only [pottsDirectFiniteQuery] using
      pottsDirect_query_polynomialBound
  responseLengthBound := by
    simpa only [pottsDirectFiniteQuery, List.map_singleton,
      planarHolantTarget, Potts.holant_dartExpansion_rational] using
      pottsDirect_response_polynomialBound

/-- Conditional challenge-level hardness of the explicit fixed rational
palette. The named three-colouring completeness hypothesis remains visible. -/
theorem rationalPotts_isSharpPHard_of_queryMachine
    (hanchor : PlanarThreeColouringsSharpPComplete)
    (queryMachine : PottsDirectQueryMachine) :
    IsSharpPHard Potts.rationalPottsPresentation :=
  isSharpPHard_of_pottsEncodedReduction
    Potts.rationalPottsPresentation hanchor
      (pottsDirectEncoded queryMachine)

end Undec.Core.Holant.Bridge
