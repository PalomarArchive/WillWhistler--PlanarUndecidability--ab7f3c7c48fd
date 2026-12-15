module

public import Undec.Core.Holant.Problem.PlanarPottsRadialE5RedSelectedCardinality
public import Undec.Core.Holant.Problem.PlanarPottsRadialE5BlueRedPartition
public import Undec.Core.Holant.Problem.PlanarPottsRadialE5BlueSelectedSorted

/-!
# The E5 red-path degree barrier on official sorted edge occurrences

The physical red-path and retained blue edge indices partition the
public sorted output edge list. A nonzero flow term at the selected
degree cannot omit a whole long red path: the entire blue palette has
fewer edges than the deficit that omission creates.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

/-- The public sorted index of one retained blue edge in the E5
output. -/
noncomputable def radialE5BlueEdgeIndex
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (site : Fin source.val.edgeCount × RadialTileSlot k) :
    Fin (planarPottsSortedEdgeRepresentatives
      (radialSourceE5Input source k hk).val).length :=
  radialStretchedBlueSortedIndex source.val source.property.1 k hk
    (radialSourceJoinedMap_isPlane_of_source
      source.val source.property k hk)
    (pottsE5RedPathLength k source.val.edgeCount - 1) site

/-- The E5 blue edge labels count exactly the retained physical
blue edges, including all tile occurrences. -/
theorem radialE5BlueSite_card
    (source : PlanarPottsInput) (k : ℕ) :
    Fintype.card (Fin source.val.edgeCount × RadialTileSlot k) =
      4 * k ^ 2 * source.val.edgeCount := by
  simp [RadialTileSlot, RadialBandSlot, Fintype.card_prod]
  ring

/-- Every named red-path edge has red origin in the output map's
physical dart history. -/
theorem radialE5RedPathEdgeRepresentative_redOrigin
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (position : Fin (pottsE5RedPathLength k source.val.edgeCount - 1 + 1)) :
    RadialE5RedRepresentativeOrigin source k hk
      (radialE5RedPathEdgeRepresentative source k hk redSite position) := by
  have hred : radialSourceJoinedDartIsRed
      source.val source.property.1 k hk
      (radialE5RedSiteAt source k hk redSite) = true :=
    radialSourceJoinedExplicitRedEdgeSites_mem_red
      source.val source.property.1 k hk _
      (radialE5RedSiteAt_mem source k hk redSite)
  rcases radialE5RedPathEdgeRepresentative_cases
      source k hk redSite position with
    ⟨_, hfirst⟩ | ⟨_, hlast⟩ | ⟨step, _, _, hmiddle⟩
  · rw [hfirst]
    left
    refine ⟨(radialSourceJoinedMap source.val source.property.1
      k hk).pairing (radialE5RedSiteAt source k hk redSite), ?_, ?_⟩
    · rw [radialSourceJoinedDartIsRed_pairing]
      exact hred
    · exact radialE5OldDart_val source k hk _
  · rw [hlast]
    left
    exact ⟨radialE5RedSiteAt source k hk redSite, hred,
      radialE5OldDart_val source k hk _⟩
  · rw [hmiddle]
    right
    exact ⟨redSite, step, Or.inl rfl⟩

/-- A named red-path index can never be a retained compact blue
index. -/
theorem radialE5RedIndex_ne_blueIndex
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (position : Fin (pottsE5RedPathLength k source.val.edgeCount - 1 + 1))
    (blueSite : Fin source.val.edgeCount × RadialTileSlot k) :
    radialE5RedPathEdgeIndex source k hk redSite position ≠
      radialE5BlueEdgeIndex source k hk blueSite := by
  intro heq
  have hget := congrArg
    (fun index => (planarPottsSortedEdgeRepresentatives
      (radialSourceE5Input source k hk).val)[index]) heq
  rw [radialE5RedPathEdgeIndex_get] at hget
  unfold radialE5BlueEdgeIndex radialSourceE5Input at hget
  rw [radialStretchedBlueSortedIndex_getElem] at hget
  exact (radialE5BlueRepresentative_not_redOrigin
    source k hk blueSite)
    (hget ▸ radialE5RedPathEdgeRepresentative_redOrigin
      source k hk redSite position)

/-- All named red-path public indices. -/
noncomputable def radialE5AllRedPathIndices
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k) :
    Finset (Fin (planarPottsSortedEdgeRepresentatives
      (radialSourceE5Input source k hk).val).length) :=
  (Finset.univ : Finset
    (Fin (source.val.edgeCount * (2 * k * (k + 1))) ×
      Fin (pottsE5RedPathLength k source.val.edgeCount - 1 + 1))).image
      (fun occurrence => radialE5RedPathEdgeIndex source k hk
        occurrence.1 occurrence.2)

/-- All retained compact blue public indices. -/
noncomputable def radialE5AllBlueIndices
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k) :
    Finset (Fin (planarPottsSortedEdgeRepresentatives
      (radialSourceE5Input source k hk).val).length) :=
  (Finset.univ : Finset
    (Fin source.val.edgeCount × RadialTileSlot k)).image
      (radialE5BlueEdgeIndex source k hk)

/-- The red and blue public index images are disjoint. -/
theorem radialE5AllRedBlueIndices_disjoint
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k) :
    Disjoint (radialE5AllRedPathIndices source k hk)
      (radialE5AllBlueIndices source k hk) := by
  apply Finset.disjoint_left.mpr
  intro index hred hblue
  obtain ⟨⟨redSite, position⟩, _, rfl⟩ :=
    Finset.mem_image.mp hred
  obtain ⟨blueSite, _, hblueEq⟩ := Finset.mem_image.mp hblue
  exact (radialE5RedIndex_ne_blueIndex source k hk
    redSite position blueSite) hblueEq.symm

/-- The red-path index image has the exact physical red edge count. -/
theorem radialE5AllRedPathIndices_card
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k) :
    (radialE5AllRedPathIndices source k hk).card =
      (source.val.edgeCount * (2 * k * (k + 1))) *
        pottsE5RedPathLength k source.val.edgeCount := by
  unfold radialE5AllRedPathIndices
  rw [radialE5RedPathEdgeIndices_card]
  have hlength : 1 ≤ pottsE5RedPathLength k source.val.edgeCount := by
    have hp := radialE5RedExtra_pos source k hk
    omega
  rw [Nat.sub_add_cancel hlength]

/-- The retained blue index image has the exact physical blue edge
count. -/
theorem radialE5AllBlueIndices_card
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k) :
    (radialE5AllBlueIndices source k hk).card =
      4 * k ^ 2 * source.val.edgeCount := by
  unfold radialE5AllBlueIndices
  have hinj : Function.Injective
      (radialE5BlueEdgeIndex source k hk) :=
    radialStretchedBlueSortedIndex_injective
      source.val source.property.1 k hk
      (radialSourceJoinedMap_isPlane_of_source
        source.val source.property k hk)
      (pottsE5RedPathLength k source.val.edgeCount - 1)
  rw [Finset.card_image_of_injective _ hinj]
  simpa only [Finset.card_univ] using radialE5BlueSite_card source k

/-- The named physical red paths and retained blue edges partition
every public sorted E5 edge occurrence. -/
theorem radialE5AllRedBlueIndices_partition
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k) :
    radialE5AllRedPathIndices source k hk ∪
      radialE5AllBlueIndices source k hk = Finset.univ := by
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [Finset.card_univ, Fintype.card_fin,
    Finset.card_union_of_disjoint
      (radialE5AllRedBlueIndices_disjoint source k hk),
    radialE5AllRedPathIndices_card,
    radialE5AllBlueIndices_card,
    planarPottsSortedEdgeRepresentatives_length,
    planarPottsEdgeRepresentatives_card_eq_edgeCount
      (radialSourceE5Input source k hk).val
      (radialSourceE5Input source k hk).property.1,
    radialSourceE5Input_edgeCount]
  unfold pottsE5StretchedEdgeCount
  apply le_of_eq
  ring

/-- Selected blue output indices are exactly the images of selected
physical blue sites. -/
theorem radialE5SelectedBlueIndices_eq_image
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (selectedEdges : Finset (Fin
      (planarPottsSortedEdgeRepresentatives
        (radialSourceE5Input source k hk).val).length)) :
    radialE5AllBlueIndices source k hk ∩ selectedEdges =
      (radialE5SelectedBlueSites source k hk selectedEdges).image
        (radialE5BlueEdgeIndex source k hk) := by
  ext index
  constructor
  · intro hselected
    obtain ⟨site, _, rfl⟩ :=
      Finset.mem_image.mp (Finset.mem_inter.mp hselected).1
    exact Finset.mem_image.mpr
      ⟨site, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_inter.mp hselected).2⟩, rfl⟩
  · intro hselected
    obtain ⟨site, hsite, rfl⟩ := Finset.mem_image.mp hselected
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_image.mpr ⟨site, Finset.mem_univ _, rfl⟩,
        (Finset.mem_filter.mp hsite).2⟩

/-- The selected public blue index count is the selected physical
blue-site count. -/
theorem radialE5SelectedBlueIndices_card
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (selectedEdges : Finset (Fin
      (planarPottsSortedEdgeRepresentatives
        (radialSourceE5Input source k hk).val).length)) :
    (radialE5AllBlueIndices source k hk ∩ selectedEdges).card =
      (radialE5SelectedBlueSites source k hk selectedEdges).card := by
  rw [radialE5SelectedBlueIndices_eq_image]
  apply Finset.card_image_of_injective
  exact radialStretchedBlueSortedIndex_injective
    source.val source.property.1 k hk
    (radialSourceJoinedMap_isPlane_of_source
      source.val source.property k hk)
    (pottsE5RedPathLength k source.val.edgeCount - 1)

/-- Every nonzero public E5 flow term splits its selected edge count
into complete red paths and retained blue edge occurrences. -/
theorem radialE5SelectedEdges_card_red_add_blue_of_nonzero_flow
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (q : ℤ)
    (selectedEdges : Finset (Fin
      (planarPottsSortedEdgeRepresentatives
        (radialSourceE5Input source k hk).val).length))
    (hnonzero :
      flowSupportCoefficient q
        (planarPottsSubsetGraphicRank (radialSourceE5Input source k hk))
        (planarPottsSortedSelectedDarts
          (radialSourceE5Input source k hk) selectedEdges) ≠ 0) :
    selectedEdges.card =
      (radialE5SelectedRedSites source k hk selectedEdges).card *
        pottsE5RedPathLength k source.val.edgeCount +
      (radialE5SelectedBlueSites source k hk selectedEdges).card := by
  have hsplit : selectedEdges =
      (radialE5AllRedPathIndices source k hk ∩ selectedEdges) ∪
        (radialE5AllBlueIndices source k hk ∩ selectedEdges) := by
    ext index
    constructor
    · intro hselected
      have hpart : index ∈ radialE5AllRedPathIndices source k hk ∪
          radialE5AllBlueIndices source k hk := by
        rw [radialE5AllRedBlueIndices_partition]
        exact Finset.mem_univ _
      rcases Finset.mem_union.mp hpart with hred | hblue
      · exact Finset.mem_union.mpr
          (Or.inl (Finset.mem_inter.mpr ⟨hred, hselected⟩))
      · exact Finset.mem_union.mpr
          (Or.inr (Finset.mem_inter.mpr ⟨hblue, hselected⟩))
    · intro hselected
      rcases Finset.mem_union.mp hselected with hred | hblue
      · exact (Finset.mem_inter.mp hred).2
      · exact (Finset.mem_inter.mp hblue).2
  have hdisjoint : Disjoint
      (radialE5AllRedPathIndices source k hk ∩ selectedEdges)
      (radialE5AllBlueIndices source k hk ∩ selectedEdges) := by
    apply Finset.disjoint_left.mpr
    intro index hred hblue
    exact (Finset.disjoint_left.mp
      (radialE5AllRedBlueIndices_disjoint source k hk))
      (Finset.mem_inter.mp hred).1 (Finset.mem_inter.mp hblue).1
  have hlength : 1 ≤ pottsE5RedPathLength k source.val.edgeCount := by
    have hp := radialE5RedExtra_pos source k hk
    omega
  calc
    selectedEdges.card =
        (radialE5AllRedPathIndices source k hk ∩ selectedEdges).card +
          (radialE5AllBlueIndices source k hk ∩ selectedEdges).card := by
      calc
        selectedEdges.card =
            ((radialE5AllRedPathIndices source k hk ∩ selectedEdges) ∪
              (radialE5AllBlueIndices source k hk ∩ selectedEdges)).card :=
          congrArg Finset.card hsplit
        _ = _ := Finset.card_union_of_disjoint hdisjoint
    _ = (radialE5SelectedRedSites source k hk selectedEdges).card *
          pottsE5RedPathLength k source.val.edgeCount +
        (radialE5SelectedBlueSites source k hk selectedEdges).card := by
      simp only [radialE5AllRedPathIndices]
      rw [radialE5SelectedRedPathIndices_card_of_nonzero_flow
        source k hk q selectedEdges hnonzero,
        radialE5SelectedBlueIndices_card]
      congr 1
      rw [Nat.sub_add_cancel hlength]

/-- At the E5 coefficient degree, a nonzero official flow term
selects every physical red path in full. -/
theorem radialE5SelectedRedSites_eq_univ_of_target_degree_nonzero_flow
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
    radialE5SelectedRedSites source k hk selectedEdges = Finset.univ := by
  let redSites := radialE5SelectedRedSites source k hk selectedEdges
  let blueSites := radialE5SelectedBlueSites source k hk selectedEdges
  let length := pottsE5RedPathLength k source.val.edgeCount
  let redCount := source.val.edgeCount * (2 * k * (k + 1))
  let blueCount := 4 * k ^ 2 * source.val.edgeCount
  have hsize := radialE5SelectedEdges_card_red_add_blue_of_nonzero_flow
    source k hk q selectedEdges hnonzero
  have hblue : blueSites.card ≤ blueCount := by
    calc
      blueSites.card ≤ Fintype.card
          (Fin source.val.edgeCount × RadialTileSlot k) :=
        Finset.card_le_univ blueSites
      _ = blueCount := radialE5BlueSite_card source k
  have hlength : length = blueCount := rfl
  have hlengthPos : 0 < length := by
    have hsource : 0 < source.val.edgeCount := by
      have hdart := source.property.2.1
      rw [MapCode.dartCount_eq_two_mul_edgeCount
        source.val source.property.1] at hdart
      omega
    exact pottsE5RedPathLength_pos k source.val.edgeCount hk hsource
  have htarget : pottsE5FlowTargetDegree k source.val.edgeCount =
      redCount * length + blueCount / 2 := by
    dsimp only [redCount, length, blueCount]
    unfold pottsE5FlowTargetDegree
    have hhalf : (4 * k ^ 2 * source.val.edgeCount) / 2 =
        2 * k ^ 2 * source.val.edgeCount := by
      have hdouble : 4 * k ^ 2 * source.val.edgeCount =
          (2 * k ^ 2 * source.val.edgeCount) * 2 := by ring
      rw [hdouble]
      omega
    rw [hhalf]
    unfold pottsE5RedPathLength
    ring
  by_contra hnot
  have hcard : redSites.card < redCount := by
    have hstrict : redSites ⊂
        (Finset.univ : Finset (Fin redCount)) :=
      Finset.ssubset_univ_iff.mpr hnot
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_lt_card hstrict
  have hmul : redSites.card * length + length ≤
      redCount * length := by
    have hle : redSites.card + 1 ≤ redCount := by omega
    have h := Nat.mul_le_mul_right length hle
    nlinarith
  have hsize' : redSites.card * length + blueSites.card =
      redCount * length + blueCount / 2 := by
    calc
      _ = selectedEdges.card := hsize.symm
      _ = _ := hdegree.trans htarget
  have hhalfPositive : 0 < blueCount / 2 := by
    dsimp only [blueCount]
    have hsource : 0 < source.val.edgeCount := by
      have hdart := source.property.2.1
      rw [MapCode.dartCount_eq_two_mul_edgeCount
        source.val source.property.1] at hdart
      omega
    have hproduct : 0 < 2 * k ^ 2 * source.val.edgeCount := by
      positivity
    have hdouble : 4 * k ^ 2 * source.val.edgeCount =
        (2 * k ^ 2 * source.val.edgeCount) * 2 := by ring
    rw [hdouble]
    omega
  omega

/-- Every named public red-path edge is selected in a nonzero E5
flow term at the target degree. -/
theorem radialE5AllRedPathIndices_subset_selected_of_target_degree_nonzero_flow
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
    radialE5AllRedPathIndices source k hk ⊆ selectedEdges := by
  have hall := radialE5SelectedRedSites_eq_univ_of_target_degree_nonzero_flow
    source k hk q selectedEdges hdegree hnonzero
  intro index hred
  obtain ⟨⟨redSite, position⟩, _, rfl⟩ := Finset.mem_image.mp hred
  exact (radialE5RedPathEdgeIndex_mem_iff_selectedSite_of_nonzero_flow
    source k hk q selectedEdges redSite position hnonzero).mpr
      (by rw [hall]; exact Finset.mem_univ _)

/-- The blue edge selection in every nonzero target-degree term
contains exactly half the physical blue edges. -/
theorem radialE5SelectedBlueSites_card_of_target_degree_nonzero_flow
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
    (radialE5SelectedBlueSites source k hk selectedEdges).card =
      2 * k ^ 2 * source.val.edgeCount := by
  have hall := radialE5SelectedRedSites_eq_univ_of_target_degree_nonzero_flow
    source k hk q selectedEdges hdegree hnonzero
  have hsize := radialE5SelectedEdges_card_red_add_blue_of_nonzero_flow
    source k hk q selectedEdges hnonzero
  rw [hall, Finset.card_univ, Fintype.card_fin, hdegree] at hsize
  have htarget : pottsE5FlowTargetDegree k source.val.edgeCount =
      (source.val.edgeCount * (2 * k * (k + 1))) *
        pottsE5RedPathLength k source.val.edgeCount +
          2 * k ^ 2 * source.val.edgeCount := by
    unfold pottsE5FlowTargetDegree pottsE5RedPathLength
    ring
  rw [htarget] at hsize
  omega

end Undec.Core.Holant.Problem
