module

public import Undec.Core.Holant.Problem.PlanarPottsRadialE5PhaseSubset
public import Undec.Core.Holant.Problem.PlanarPottsFlowBridgeVanishing
public import Undec.Core.Holant.Problem.PlanarPottsRadialE5WeightAlgebra

@[expose] public section

set_option maxHeartbeats 1000000

/-!
# Reindexing the E5 target coefficient by source-edge phases

The official flow polynomial uses paired-dart representatives. We
first reindex its coefficient through the public sorted edge list.
The physical red/blue classification then restricts every nonzero
target-degree term to the injective image of source-edge phase
subsets. The circuit-count value formula remains an explicit premise.
-/

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

/-- The official paired-dart flow coefficient is the same finite
selection sum over the public sorted edge-occurrence indices. -/
theorem planarPottsFlowPolynomial_coeff_eq_sortedSelectionSum
    (input : PlanarPottsInput) (q : ℤ) (degree : ℕ) :
    (flowSupportPolynomial q
      (planarPottsEdgeRepresentatives input.val)
      (planarPottsSubsetGraphicRank input)).coeff degree =
      ∑ selected : Finset
        (Fin (planarPottsSortedEdgeRepresentatives input.val).length),
        if selected.card = degree then
          flowSupportCoefficient q
            (planarPottsSubsetGraphicRank input)
            (planarPottsSortedSelectedDarts input selected)
        else 0 := by
  rw [flowSupportPolynomial_coeff_eq_sum_card]
  rw [← planarPottsSortedRepresentative_image_univ input,
    Finset.powerset_image]
  rw [Finset.sum_image]
  · simp only [Finset.powerset_univ]
    apply Finset.sum_congr rfl
    intro selected _
    change (if (planarPottsSortedSelectedDarts input selected).card =
        degree then
      flowSupportCoefficient q (planarPottsSubsetGraphicRank input)
        (planarPottsSortedSelectedDarts input selected)
      else 0) = _
    rw [planarPottsSortedSelectedDarts_card]
  · intro first _ second _ heq
    exact (Finset.image_injective
      (planarPottsSortedRepresentative_injective input)) heq

/-- The target coefficient is the sum over the injectively named
canonical phase subsets. An absent degree or zero-flow phase
contributes zero. This theorem needs no circuit formula. -/
theorem radialE5TargetCoeff_eq_phaseSubsetSum
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (q : ℤ) :
    (flowSupportPolynomial q
      (planarPottsEdgeRepresentatives
        (radialSourceE5Input source k hk).val)
      (planarPottsSubsetGraphicRank
        (radialSourceE5Input source k hk))).coeff
          (pottsE5FlowTargetDegree k source.val.edgeCount) =
      ∑ verticalTiles : Finset (Fin source.val.edgeCount),
        if (radialE5EdgesOfVerticalTiles source k hk verticalTiles).card =
            pottsE5FlowTargetDegree k source.val.edgeCount then
          flowSupportCoefficient q
            (planarPottsSubsetGraphicRank
              (radialSourceE5Input source k hk))
            (planarPottsSortedSelectedDarts
              (radialSourceE5Input source k hk)
              (radialE5EdgesOfVerticalTiles source k hk verticalTiles))
        else 0 := by
  let output := radialSourceE5Input source k hk
  let degree := pottsE5FlowTargetDegree k source.val.edgeCount
  let phase := radialE5EdgesOfVerticalTiles source k hk
  let term (selected : Finset
      (Fin (planarPottsSortedEdgeRepresentatives output.val).length)) :=
    if selected.card = degree then
      flowSupportCoefficient q
        (planarPottsSubsetGraphicRank output)
        (planarPottsSortedSelectedDarts output selected)
    else 0
  change (flowSupportPolynomial q
    (planarPottsEdgeRepresentatives output.val)
    (planarPottsSubsetGraphicRank output)).coeff degree =
      ∑ verticalTiles : Finset (Fin source.val.edgeCount),
        term (phase verticalTiles)
  rw [planarPottsFlowPolynomial_coeff_eq_sortedSelectionSum]
  change (∑ selected : Finset
      (Fin (planarPottsSortedEdgeRepresentatives output.val).length),
      term selected) =
    ∑ verticalTiles : Finset (Fin source.val.edgeCount),
      term (phase verticalTiles)
  have hsub : (Finset.univ.image phase : Finset
      (Finset (Fin (planarPottsSortedEdgeRepresentatives
        output.val).length))) ⊆ Finset.univ := Finset.subset_univ _
  have hzero : ∀ selected ∈ (Finset.univ : Finset
      (Finset (Fin (planarPottsSortedEdgeRepresentatives
        output.val).length))), selected ∉ Finset.univ.image phase →
      term selected = 0 := by
    intro selected _ hnot
    by_cases hcard : selected.card = degree
    · by_cases hflow : flowSupportCoefficient q
          (planarPottsSubsetGraphicRank output)
          (planarPottsSortedSelectedDarts output selected) = 0
      · simp [term, hcard, hflow]
      · have hclassified := radialE5SelectedEdges_eq_ofVerticalTiles
          source k hk q selected hcard hflow
        apply False.elim
        apply hnot
        exact Finset.mem_image.mpr
          ⟨radialE5VerticalTiles source k hk selected,
            Finset.mem_univ _, hclassified.symm⟩
    · simp [term, hcard]
  calc
    (∑ selected : Finset
        (Fin (planarPottsSortedEdgeRepresentatives output.val).length),
        term selected) =
      ∑ selected ∈ (Finset.univ.image phase : Finset
        (Finset (Fin (planarPottsSortedEdgeRepresentatives
          output.val).length))), term selected := by
        exact (Finset.sum_subset hsub hzero).symm
    _ = ∑ verticalTiles : Finset (Fin source.val.edgeCount),
        term (phase verticalTiles) := by
      apply Finset.sum_image
      intro first _ second _ heq
      exact radialE5EdgesOfVerticalTiles_injective source k hk heq

end Undec.Core.Holant.Problem
