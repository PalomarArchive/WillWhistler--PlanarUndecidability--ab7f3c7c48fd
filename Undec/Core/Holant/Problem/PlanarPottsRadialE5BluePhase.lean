module

public import Undec.Core.Holant.Problem.PlanarPottsRadialE5RedLegSelection
public import Undec.Core.Holant.Problem.PlanarPottsRadialBlueAlternatingMatching

/-!
# Blue phases of nonzero E5 target-degree terms

All red legs are selected at the target degree. At each old
trivalent vertex, flow cancellation excludes a lone selected red
leg, and the global half-blue count forces exactly one incident blue
edge. The existing radial matching theorem then gives one of the
two alternating phases on each source-edge tile.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

/-- Sum of the selected physical blue slots over source-edge tiles
equals the selected blue-site count. -/
theorem radialE5SelectedBlueSites_card_eq_sum_tile_card
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (selectedEdges : Finset (Fin
      (planarPottsSortedEdgeRepresentatives
        (radialSourceE5Input source k hk).val).length)) :
    (radialE5SelectedBlueSites source k hk selectedEdges).card =
      ∑ tile : Fin source.val.edgeCount,
        (radialJoinedSelectedBlueAtTile source.val k
          (radialE5SelectedBlueSites source k hk selectedEdges) tile).card := by
  let selected := radialE5SelectedBlueSites source k hk selectedEdges
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun site : Fin source.val.edgeCount × RadialTileSlot k => site.1)
    (s := selected)
    (t := (Finset.univ : Finset (Fin source.val.edgeCount)))
    (by intro site hsite; exact Finset.mem_univ _)
  rw [h]
  apply Finset.sum_congr rfl
  intro tile _
  change (selected.filter fun site => site.1 = tile).card =
    (radialJoinedSelectedBlueAtTile source.val k selected tile).card
  symm
  apply Finset.card_bij (fun slot _ => (tile, slot))
  · intro slot hslot
    simp only [radialJoinedSelectedBlueAtTile, Finset.mem_filter,
      Finset.mem_univ, true_and] at hslot
    exact Finset.mem_filter.mpr ⟨hslot, rfl⟩
  · intro first _ second _ heq
    exact congrArg Prod.snd heq
  · intro site hsite
    have hmem := Finset.mem_filter.mp hsite
    refine ⟨site.2, ?_, ?_⟩
    · simp only [radialJoinedSelectedBlueAtTile, Finset.mem_filter,
        Finset.mem_univ, true_and]
      have hpair : (tile, site.2) = site :=
        Prod.ext hmem.2.symm rfl
      rw [hpair]
      exact hmem.1
    · exact Prod.ext hmem.2.symm rfl

/-- For a nonzero target-degree public term, every physical blue
tile selects either its vertical phase or its horizontal phase. -/
theorem radialE5BlueTile_vertical_or_horizontal_of_target_degree_nonzero_flow
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (q : ℤ)
    (selectedEdges : Finset (Fin
      (planarPottsSortedEdgeRepresentatives
        (radialSourceE5Input source k hk).val).length))
    (hdegree : selectedEdges.card =
      pottsE5FlowTargetDegree k source.val.edgeCount)
    (hnonzero :
      flowSupportCoefficient q
        (planarPottsSubsetGraphicRank (radialSourceE5Input source k hk))
        (planarPottsSortedSelectedDarts
          (radialSourceE5Input source k hk) selectedEdges) ≠ 0) :
    ∀ tile : Fin source.val.edgeCount,
      (fun slot => decide (slot ∈
        radialJoinedSelectedBlueAtTile source.val k
          (radialE5SelectedBlueSites source k hk selectedEdges) tile)) =
          radialTileBlueVertical ∨
      (fun slot => decide (slot ∈
        radialJoinedSelectedBlueAtTile source.val k
          (radialE5SelectedBlueSites source k hk selectedEdges) tile)) =
          (fun slot => !radialTileBlueVertical slot) := by
  let blueSites := radialE5SelectedBlueSites source k hk selectedEdges
  let perTile := radialJoinedSelectedBlueAtTile source.val k blueSites
  have hblueCount := radialE5SelectedBlueSites_card_of_target_degree_nonzero_flow
    source k hk q selectedEdges hdegree hnonzero
  have hsum := radialE5SelectedBlueSites_card_eq_sum_tile_card
    source k hk selectedEdges
  have hslotCard : Fintype.card (RadialTileSlot k) = 4 * k ^ 2 := by
    simp [RadialTileSlot, RadialBandSlot, Fintype.card_prod]
    ring
  have hglobal : 2 * (∑ tile : Fin source.val.edgeCount,
      (perTile tile).card) =
      Fintype.card (Fin source.val.edgeCount) *
        Fintype.card (RadialTileSlot k) := by
    rw [← hsum, hblueCount, hslotCard]
    simp only [Fintype.card_fin]
    ring
  have hnoDegreeOne (tile : Fin source.val.edgeCount)
      (slot : RadialTileSlot k) :
      radialBlueLocalSelectedDegree k hk (perTile tile) slot ≠ 1 := by
    have hred :=
      radialE5BlueMainRedDart_selected_of_target_degree_nonzero_flow
        source k hk q selectedEdges hdegree hnonzero tile slot
    have hno : ¬ HasSelectedDartDegreeOneAt
        (radialSourceE5Input source k hk)
        (pairedDartSelection (radialSourceE5Input source k hk)
          (selectedSortedRepresentativeDarts
            (radialSourceE5Input source k hk) selectedEdges))
        (radialE5BlueMainDart source k hk tile slot 0) := by
      intro hdegreeOne
      exact hnonzero
        (planarPottsSorted_flowSupportCoefficient_eq_zero_of_selectedDart_degreeOne
          (radialSourceE5Input source k hk) q selectedEdges
          (radialE5BlueMainDart source k hk tile slot 0) hdegreeOne)
    exact radialE5BlueLocalSelectedDegree_ne_one_of_sorted_selection
      source k hk selectedEdges tile slot hred hno
  exact radialBlueSelected_globalHalf_orientations k hk perTile
    hnoDegreeOne hglobal

end Undec.Core.Holant.Problem
