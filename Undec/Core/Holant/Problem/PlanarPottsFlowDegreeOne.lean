module

public import Undec.Core.Holant.Problem.FiniteMultigraphFlowBridge
public import Undec.Core.Holant.Problem.PlanarPottsSubsetGraphicRank
public import Undec.Core.Holant.Problem.PlanarPottsSelectedGraphQuotient
public import Undec.Core.Holant.Problem.PlanarPottsDiagonalRankPolynomial

/-!
# Degree-one flow cancellation on a public Potts map

The sorted occurrence graph and the official map use the same named
edge occurrences. Their selected-component quotients agree, so the
abstract degree-one flow cancellation transfers to the coefficient
defined directly on the public map's paired-dart representatives.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open scoped Classical

/-- The intrinsic public-map rank equals sorted occurrence-graph
rank for every selected edge occurrence set. -/
theorem planarPottsSorted_graphicRank_eq_public
    (input : PlanarPottsInput)
    (selected : Finset
      (Fin (planarPottsSortedEdgeRepresentatives input.val).length)) :
    (planarPottsSortedOccurrenceGraph input).graphicRank selected =
      planarPottsSubsetGraphicRank input
        (planarPottsSortedSelectedDarts input selected) := by
  unfold EdgeOccurrenceGraph.graphicRank
    planarPottsSubsetGraphicRank
  rw [Fintype.card_fin,
    ← planarPottsSorted_componentCount_eq_public input selected]
  exact congrArg
    (fun count : ℕ => count -
      planarPottsSubsetComponentCount input
        (planarPottsSortedSelectedDarts input selected))
    (planarPottsCanonicalVertexCount_eq_vertexCount input)

/-- Reindexing the inclusion-exclusion coefficient from public darts
to sorted edge occurrences preserves its exact integer value. -/
theorem planarPottsSorted_flowSupportCoefficient_eq_public
    (input : PlanarPottsInput) (q : ℤ)
    (selected : Finset
      (Fin (planarPottsSortedEdgeRepresentatives input.val).length)) :
    flowSupportCoefficient q
      (planarPottsSubsetGraphicRank input)
      (planarPottsSortedSelectedDarts input selected) =
        flowSupportCoefficient q
          (planarPottsSortedOccurrenceGraph input).graphicRank
          selected := by
  classical
  let representative : Fin
      (planarPottsSortedEdgeRepresentatives input.val).length →
        Fin input.val.dartCount :=
    fun edge => (planarPottsSortedEdgeRepresentatives input.val)[edge]
  have hinjective : Function.Injective representative :=
    planarPottsSortedRepresentative_injective input
  have hpowerset :
      (planarPottsSortedSelectedDarts input selected).powerset =
        selected.powerset.image
          (planarPottsSortedSelectedDarts input) := by
    unfold planarPottsSortedSelectedDarts
    rw [Finset.powerset_image]
  unfold flowSupportCoefficient
  rw [hpowerset, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro subset hsubset
    simp only [planarPottsSortedSelectedDarts_card,
      ← planarPottsSorted_graphicRank_eq_public input subset]
  · intro first _ second _ heq
    exact (Finset.image_injective hinjective) heq

/-- A degree-one vertex in the sorted occurrence graph makes the
corresponding selected public-map flow coefficient vanish. -/
theorem planarPottsSorted_flowSupportCoefficient_eq_zero_of_degreeOne
    (input : PlanarPottsInput) (q : ℤ)
    (selected : Finset
      (Fin (planarPottsSortedEdgeRepresentatives input.val).length))
    (edge : Fin (planarPottsSortedEdgeRepresentatives input.val).length)
    (leaf : Fin (planarPottsCanonicalVertexCount input))
    (hedge : edge ∈ selected)
    (hends :
      ((planarPottsSortedOccurrenceGraph input).source edge = leaf ∧
        (planarPottsSortedOccurrenceGraph input).target edge ≠ leaf) ∨
      ((planarPottsSortedOccurrenceGraph input).target edge = leaf ∧
        (planarPottsSortedOccurrenceGraph input).source edge ≠ leaf))
    (hunique : ∀ other ∈ selected,
      (planarPottsSortedOccurrenceGraph input).source other = leaf ∨
        (planarPottsSortedOccurrenceGraph input).target other = leaf →
          other = edge) :
    flowSupportCoefficient q
      (planarPottsSubsetGraphicRank input)
      (planarPottsSortedSelectedDarts input selected) = 0 := by
  rw [planarPottsSorted_flowSupportCoefficient_eq_public]
  exact EdgeOccurrenceGraph.flowSupportCoefficient_eq_zero_of_degreeOne
    (planarPottsSortedOccurrenceGraph input)
      q selected edge leaf hedge hends hunique

end Undec.Core.Holant.Problem
