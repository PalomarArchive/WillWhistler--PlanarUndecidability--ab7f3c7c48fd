module

public import Undec.Core.Holant.Problem.PlanarPottsRadialE5BluePhase

/-!
# Source-edge subsets encoded by E5 blue phases

Each nonzero target-degree E5 term chooses a vertical or horizontal
blue phase on each source-edge tile. The tiles choosing the vertical
phase form a canonical subset of source-edge occurrences. This file
identifies exactly the corresponding selected physical blue sites
and public sorted edges, without assuming simple or loopless input.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

/-- The source-edge occurrences whose E5 tile has the vertical blue
phase in a selected public edge set. -/
noncomputable def radialE5VerticalTiles
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (selectedEdges : Finset (Fin
      (planarPottsSortedEdgeRepresentatives
        (radialSourceE5Input source k hk).val).length)) :
    Finset (Fin source.val.edgeCount) :=
  Finset.univ.filter fun tile =>
    (fun slot => decide (slot ∈
      radialJoinedSelectedBlueAtTile source.val k
        (radialE5SelectedBlueSites source k hk selectedEdges) tile)) =
      radialTileBlueVertical

/-- Physical blue sites chosen by a subset of source-edge tiles.
Each tile selects the blue edges whose orientation equals its phase. -/
noncomputable def radialE5BlueSitesOfVerticalTiles
    (source : PlanarPottsInput) (k : ℕ)
    (verticalTiles : Finset (Fin source.val.edgeCount)) :
    Finset (Fin source.val.edgeCount × RadialTileSlot k) :=
  Finset.univ.filter fun site =>
    radialTileBlueVertical site.2 = decide (site.1 ∈ verticalTiles)

/-- At every physical tile slot, selected blue-site membership is
equivalent to the orientation specified by the canonical tile subset. -/
theorem radialE5SelectedBlueSite_iff_verticalTilePhase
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
          (radialSourceE5Input source k hk) selectedEdges) ≠ 0)
    (tile : Fin source.val.edgeCount) (slot : RadialTileSlot k) :
    (tile, slot) ∈ radialE5SelectedBlueSites source k hk selectedEdges ↔
      radialTileBlueVertical slot =
        decide (tile ∈ radialE5VerticalTiles source k hk selectedEdges) := by
  let selectedBlue := radialE5SelectedBlueSites source k hk selectedEdges
  let localBlue := radialJoinedSelectedBlueAtTile source.val k selectedBlue tile
  have hlocal : slot ∈ localBlue ↔ (tile, slot) ∈ selectedBlue := by
    simp [localBlue, radialJoinedSelectedBlueAtTile]
  have hvertical : tile ∈ radialE5VerticalTiles source k hk selectedEdges ↔
      (fun position => decide (position ∈ localBlue)) =
        radialTileBlueVertical := by
    simp [radialE5VerticalTiles, localBlue, selectedBlue]
  rcases radialE5BlueTile_vertical_or_horizontal_of_target_degree_nonzero_flow
      source k hk q selectedEdges hdegree hnonzero tile with
    hfirst | hsecond
  · have htile : tile ∈ radialE5VerticalTiles source k hk selectedEdges :=
      hvertical.mpr hfirst
    rw [decide_eq_true_eq.mpr htile]
    have hslot : decide (slot ∈ localBlue) =
        radialTileBlueVertical slot := congrFun hfirst slot
    constructor
    · intro hselected
      have hdec : decide (slot ∈ localBlue) = true :=
        decide_eq_true_eq.mpr (hlocal.mpr hselected)
      exact hslot.symm ▸ hdec
    · intro hcolour
      have hdec : decide (slot ∈ localBlue) = true :=
        hslot.trans hcolour
      exact hlocal.mp (decide_eq_true_eq.mp hdec)
  · have htile : tile ∉ radialE5VerticalTiles source k hk selectedEdges := by
      intro htile
      have hsame := hvertical.mp htile
      have hbool := congrFun (hsame.symm.trans hsecond) slot
      cases hcolour : radialTileBlueVertical slot <;>
        simp_all
    rw [decide_eq_false_iff_not.mpr htile]
    have hslot : decide (slot ∈ localBlue) =
        !radialTileBlueVertical slot := congrFun hsecond slot
    constructor
    · intro hselected
      have hdec : decide (slot ∈ localBlue) = true :=
        decide_eq_true_eq.mpr (hlocal.mpr hselected)
      rw [hslot] at hdec
      cases hcolour : radialTileBlueVertical slot <;> simp_all
    · intro hcolour
      have hdec : decide (slot ∈ localBlue) = true := by
        rw [hslot, hcolour]
        rfl
      exact hlocal.mp (decide_eq_true_eq.mp hdec)

/-- The selected physical blue-site set is exactly the orientation
selection of its canonical source-edge subset. -/
theorem radialE5SelectedBlueSites_eq_ofVerticalTiles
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
    radialE5SelectedBlueSites source k hk selectedEdges =
      radialE5BlueSitesOfVerticalTiles source k
        (radialE5VerticalTiles source k hk selectedEdges) := by
  ext site
  simpa [radialE5BlueSitesOfVerticalTiles] using
    (radialE5SelectedBlueSite_iff_verticalTilePhase
      source k hk q selectedEdges hdegree hnonzero site.1 site.2)

/-- Distinct source-edge subsets select distinct physical blue-site
sets, witnessed at the first vertical slot of any differing tile. -/
theorem radialE5BlueSitesOfVerticalTiles_injective
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k) :
    Function.Injective (radialE5BlueSitesOfVerticalTiles source k) := by
  let base : RadialTileSlot k :=
    (⟨0, hk⟩, (⟨0, by omega⟩, ⟨0, hk⟩))
  have hbase : radialTileBlueVertical base = true := by
    simp [radialTileBlueVertical, base]
  have hmem (verticalTiles : Finset (Fin source.val.edgeCount))
      (tile : Fin source.val.edgeCount) :
      (tile, base) ∈ radialE5BlueSitesOfVerticalTiles source k
          verticalTiles ↔ tile ∈ verticalTiles := by
    simp [radialE5BlueSitesOfVerticalTiles, hbase]
  intro first second heq
  ext tile
  have hselected :
      (tile, base) ∈ radialE5BlueSitesOfVerticalTiles source k first ↔
        (tile, base) ∈ radialE5BlueSitesOfVerticalTiles source k second := by
    rw [heq]
  exact (hmem first tile).symm.trans
    (hselected.trans (hmem second tile))

/-- The chosen blue sites occupy these exact final public sorted
edge indices. -/
noncomputable def radialE5BlueIndicesOfVerticalTiles
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount)) :
    Finset (Fin (planarPottsSortedEdgeRepresentatives
      (radialSourceE5Input source k hk).val).length) :=
  (radialE5BlueSitesOfVerticalTiles source k verticalTiles).image
    (radialE5BlueEdgeIndex source k hk)

/-- Distinct source-edge subsets also occupy distinct blue sets in
the official sorted public edge list. -/
theorem radialE5BlueIndicesOfVerticalTiles_injective
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k) :
    Function.Injective (radialE5BlueIndicesOfVerticalTiles source k hk) := by
  intro first second heq
  apply radialE5BlueSitesOfVerticalTiles_injective source k hk
  apply (Finset.image_injective
    (radialStretchedBlueSortedIndex_injective
      source.val source.property.1 k hk
      (radialSourceJoinedMap_isPlane_of_source
        source.val source.property k hk)
      (pottsE5RedPathLength k source.val.edgeCount - 1)))
  exact heq

/-- The complete public edge set corresponding to a source-edge
phase subset: all stretched red paths and its chosen blue edges. -/
noncomputable def radialE5EdgesOfVerticalTiles
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount)) :
    Finset (Fin (planarPottsSortedEdgeRepresentatives
      (radialSourceE5Input source k hk).val).length) :=
  radialE5AllRedPathIndices source k hk ∪
    radialE5BlueIndicesOfVerticalTiles source k hk verticalTiles

/-- Distinct source-edge phase subsets give distinct complete public
edge subsets, even after all red paths are added. -/
theorem radialE5EdgesOfVerticalTiles_injective
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k) :
    Function.Injective (radialE5EdgesOfVerticalTiles source k hk) := by
  intro first second heq
  let red := radialE5AllRedPathIndices source k hk
  let blue := radialE5AllBlueIndices source k hk
  let chosen (tiles : Finset (Fin source.val.edgeCount)) :=
    radialE5BlueIndicesOfVerticalTiles source k hk tiles
  change red ∪ chosen first = red ∪ chosen second at heq
  have hsubset (tiles : Finset (Fin source.val.edgeCount)) :
      chosen tiles ⊆ blue := by
    intro index hindex
    obtain ⟨site, _, rfl⟩ := Finset.mem_image.mp hindex
    exact Finset.mem_image.mpr ⟨site, Finset.mem_univ _, rfl⟩
  have hdisjoint : Disjoint red blue :=
    radialE5AllRedBlueIndices_disjoint source k hk
  have hchosen : chosen first = chosen second := by
    ext index
    constructor
    · intro hfirst
      have hblue : index ∈ blue := hsubset first hfirst
      have hunion : index ∈ red ∪ chosen second := by
        rw [← heq]
        exact Finset.mem_union.mpr (Or.inr hfirst)
      rcases Finset.mem_union.mp hunion with hred | hsecond
      · exact False.elim
          ((Finset.disjoint_left.mp hdisjoint) hred hblue)
      · exact hsecond
    · intro hsecond
      have hblue : index ∈ blue := hsubset second hsecond
      have hunion : index ∈ red ∪ chosen first := by
        rw [heq]
        exact Finset.mem_union.mpr (Or.inr hsecond)
      rcases Finset.mem_union.mp hunion with hred | hfirst
      · exact False.elim
          ((Finset.disjoint_left.mp hdisjoint) hred hblue)
      · exact hfirst
  exact radialE5BlueIndicesOfVerticalTiles_injective source k hk hchosen

/-- An E5 target-degree term with nonzero flow has precisely the
complete red paths and the chosen blue phase of its source-edge
subset; no other public edge occurrences are selected. -/
theorem radialE5SelectedEdges_eq_red_union_phaseBlue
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
    selectedEdges =
      radialE5AllRedPathIndices source k hk ∪
        radialE5BlueIndicesOfVerticalTiles source k hk
          (radialE5VerticalTiles source k hk selectedEdges) := by
  have hall :=
    radialE5AllRedPathIndices_subset_selected_of_target_degree_nonzero_flow
      source k hk q selectedEdges hdegree hnonzero
  have hblue : radialE5AllBlueIndices source k hk ∩ selectedEdges =
      radialE5BlueIndicesOfVerticalTiles source k hk
        (radialE5VerticalTiles source k hk selectedEdges) := by
    rw [radialE5SelectedBlueIndices_eq_image,
      radialE5SelectedBlueSites_eq_ofVerticalTiles
        source k hk q selectedEdges hdegree hnonzero]
    rfl
  ext index
  constructor
  · intro hselected
    have hpart : index ∈ radialE5AllRedPathIndices source k hk ∪
        radialE5AllBlueIndices source k hk := by
      rw [radialE5AllRedBlueIndices_partition]
      exact Finset.mem_univ _
    rcases Finset.mem_union.mp hpart with hred | hblueIndex
    · exact Finset.mem_union.mpr (Or.inl hred)
    · have hchosen : index ∈
          radialE5BlueIndicesOfVerticalTiles source k hk
            (radialE5VerticalTiles source k hk selectedEdges) := by
        rw [← hblue]
        exact Finset.mem_inter.mpr ⟨hblueIndex, hselected⟩
      exact Finset.mem_union.mpr (Or.inr hchosen)
  · intro hselected
    rcases Finset.mem_union.mp hselected with hred | hblueIndex
    · exact hall hred
    · rw [← hblue] at hblueIndex
      exact (Finset.mem_inter.mp hblueIndex).2

/-- The classification in the canonical complete-edge-set notation. -/
theorem radialE5SelectedEdges_eq_ofVerticalTiles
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
    selectedEdges = radialE5EdgesOfVerticalTiles source k hk
      (radialE5VerticalTiles source k hk selectedEdges) :=
  radialE5SelectedEdges_eq_red_union_phaseBlue
    source k hk q selectedEdges hdegree hnonzero

end Undec.Core.Holant.Problem
