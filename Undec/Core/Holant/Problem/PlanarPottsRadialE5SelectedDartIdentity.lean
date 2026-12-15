module

public import Undec.Core.Holant.Problem.PlanarPottsRadialE5PhaseSubset
public import Undec.Core.Holant.Problem.PlanarPottsRadialE5RedLegSelection
public import Undec.Core.Holant.Problem.PlanarPottsIteratedSelectedSeriesDarts

/-!
# Physical selected darts in the radial E5 output

The compact selection consists of every red dart and the two darts
of each blue edge chosen by a source-edge phase subset. The public
output selection consists of all stretched red edges and exactly
those chosen blue edges. These are edge occurrences, so loops and
parallel edges retain their separate physical darts.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

/-- Select all red compact darts and both darts of each blue edge
chosen by `verticalTiles`. -/
noncomputable def radialE5CompactSelectedDarts
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount)) :
    Finset (Fin (radialSourceJoinedMap source.val source.property.1
      k hk).dartCount) :=
  Finset.univ.filter fun dart =>
    radialSourceJoinedDartIsRed source.val source.property.1 k hk dart = true ∨
      ∃ site ∈ radialE5BlueSitesOfVerticalTiles source k verticalTiles,
        dart = radialJoinedBlueEdgeRepresentative
          source.val source.property.1 k hk site ∨
        dart = (radialSourceJoinedMap source.val source.property.1
          k hk).pairing
            (radialJoinedBlueEdgeRepresentative
              source.val source.property.1 k hk site)

/-- Every red subdivision site is selected in the compact map. -/
theorem radialE5CompactSelectedDarts_red_site
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount))
    (site : Fin (radialSourceJoinedMap source.val source.property.1
      k hk).dartCount)
    (hsite : site ∈ radialE5RedSubdivisionSites source k hk) :
    site ∈ radialE5CompactSelectedDarts source k hk verticalTiles := by
  simp only [radialE5CompactSelectedDarts, Finset.mem_filter,
    Finset.mem_univ, true_and]
  left
  exact radialSourceJoinedRedSubdivisionSites_mem_red
    source.val source.property.1 k hk
    (pottsE5RedPathLength k source.val.edgeCount - 1) site hsite

/-- A public output index belongs to an all-red stretched path
exactly when its sorted representative has red origin. -/
theorem radialE5RedIndex_iff_redOrigin
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (index : Fin (planarPottsSortedEdgeRepresentatives
      (radialSourceE5Input source k hk).val).length) :
    index ∈ radialE5AllRedPathIndices source k hk ↔
      RadialE5RedRepresentativeOrigin source k hk
        ((planarPottsSortedEdgeRepresentatives
          (radialSourceE5Input source k hk).val)[index]) := by
  constructor
  · intro hred
    obtain ⟨⟨redSite, position⟩, _, hindex⟩ :=
      Finset.mem_image.mp hred
    subst index
    rw [radialE5RedPathEdgeIndex_get]
    exact radialE5RedPathEdgeRepresentative_redOrigin
      source k hk redSite position
  · intro horigin
    have hpart : index ∈ radialE5AllRedPathIndices source k hk ∪
        radialE5AllBlueIndices source k hk := by
      rw [radialE5AllRedBlueIndices_partition]
      exact Finset.mem_univ _
    rcases Finset.mem_union.mp hpart with hred | hblue
    · exact hred
    · obtain ⟨site, _, hindex⟩ := Finset.mem_image.mp hblue
      have hget := congrArg
        (fun edge => (planarPottsSortedEdgeRepresentatives
          (radialSourceE5Input source k hk).val)[edge]) hindex.symm
      change (planarPottsSortedEdgeRepresentatives
          (radialSourceE5Input source k hk).val)[index] =
        (planarPottsSortedEdgeRepresentatives
          (radialSourceE5Input source k hk).val)[
            radialE5BlueEdgeIndex source k hk site] at hget
      unfold radialE5BlueEdgeIndex radialSourceE5Input at hget
      rw [radialStretchedBlueSortedIndex_getElem] at hget
      exact False.elim
        ((radialE5BlueRepresentative_not_redOrigin
          source k hk site) (hget ▸ horigin))

/-- A selected public lower-dart representative is either a red
path representative or the selected compact blue representative. -/
theorem radialE5SelectedRepresentative_iff
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount))
    (index : Fin (planarPottsSortedEdgeRepresentatives
      (radialSourceE5Input source k hk).val).length) :
    index ∈ radialE5EdgesOfVerticalTiles source k hk verticalTiles ↔
      RadialE5RedRepresentativeOrigin source k hk
        ((planarPottsSortedEdgeRepresentatives
          (radialSourceE5Input source k hk).val)[index]) ∨
        ∃ site ∈ radialE5BlueSitesOfVerticalTiles source k verticalTiles,
          (planarPottsSortedEdgeRepresentatives
            (radialSourceE5Input source k hk).val)[index] =
              radialStretchedBlueRepresentative
                source.val source.property.1 k hk
                (radialSourceJoinedMap_isPlane_of_source
                  source.val source.property k hk)
                (pottsE5RedPathLength k source.val.edgeCount - 1) site := by
  rw [radialE5EdgesOfVerticalTiles, Finset.mem_union,
    radialE5RedIndex_iff_redOrigin]
  simp only [radialE5BlueIndicesOfVerticalTiles, Finset.mem_image]
  constructor
  · rintro (hred | ⟨site, hsite, hindex⟩)
    · exact Or.inl hred
    · right
      refine ⟨site, hsite, ?_⟩
      have hget := congrArg
        (fun edge => (planarPottsSortedEdgeRepresentatives
          (radialSourceE5Input source k hk).val)[edge]) hindex.symm
      change (planarPottsSortedEdgeRepresentatives
          (radialSourceE5Input source k hk).val)[index] =
        (planarPottsSortedEdgeRepresentatives
          (radialSourceE5Input source k hk).val)[
            radialE5BlueEdgeIndex source k hk site] at hget
      unfold radialE5BlueEdgeIndex radialSourceE5Input at hget
      rw [radialStretchedBlueSortedIndex_getElem] at hget
      exact hget
  · rintro (hred | ⟨site, hsite, hvalue⟩)
    · exact Or.inl hred
    · right
      refine ⟨site, hsite, ?_⟩
      apply planarPottsSortedRepresentative_injective
        (radialSourceE5Input source k hk)
      change (planarPottsSortedEdgeRepresentatives
          (radialSourceE5Input source k hk).val)[
            radialE5BlueEdgeIndex source k hk site] =
        (planarPottsSortedEdgeRepresentatives
          (radialSourceE5Input source k hk).val)[index]
      unfold radialE5BlueEdgeIndex radialSourceE5Input
      rw [radialStretchedBlueSortedIndex_getElem]
      exact hvalue.symm

/-- The lower dart of any paired edge occurs in the sorted public
edge-occurrence list. -/
theorem planarPottsMinPair_mem_sorted
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    min dart (input.val.pairing dart) ∈
      planarPottsSortedEdgeRepresentatives input.val := by
  rw [planarPottsSortedEdgeRepresentatives, Finset.mem_sort]
  simp only [planarPottsEdgeRepresentatives, Finset.mem_filter,
    Finset.mem_univ, true_and]
  have hne : dart ≠ input.val.pairing dart :=
    (input.property.1.2.2 dart).symm
  by_cases hlt : dart < input.val.pairing dart
  · rw [min_eq_left hlt.le]
    exact hlt
  · have hreverse : input.val.pairing dart < dart :=
      lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
    rw [min_eq_right hreverse.le, input.property.1.2.1]
    exact hreverse

/-- Membership of any physical dart in the canonical official
selection is determined by its lower edge representative. -/
theorem radialE5OfficialSelectedDart_iff
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount))
    (dart : Fin (radialSourceE5Input source k hk).val.dartCount) :
    dart ∈ pairedDartSelection (radialSourceE5Input source k hk)
      (selectedSortedRepresentativeDarts
        (radialSourceE5Input source k hk)
        (radialE5EdgesOfVerticalTiles source k hk verticalTiles)) ↔
      RadialE5RedRepresentativeOrigin source k hk
        (min dart ((radialSourceE5Input source k hk).val.pairing dart)) ∨
        ∃ site ∈ radialE5BlueSitesOfVerticalTiles source k verticalTiles,
          min dart ((radialSourceE5Input source k hk).val.pairing dart) =
            radialStretchedBlueRepresentative
              source.val source.property.1 k hk
              (radialSourceJoinedMap_isPlane_of_source
                source.val source.property k hk)
              (pottsE5RedPathLength k source.val.edgeCount - 1) site := by
  let representative :=
    min dart ((radialSourceE5Input source k hk).val.pairing dart)
  obtain ⟨index, hindex⟩ := List.mem_iff_get.mp
    (planarPottsMinPair_mem_sorted
      (radialSourceE5Input source k hk) dart)
  have hselected := selectedSortedRepresentativeDarts_get_iff
    (radialSourceE5Input source k hk)
    (radialE5EdgesOfVerticalTiles source k hk verticalTiles) index
  change (planarPottsSortedEdgeRepresentatives
      (radialSourceE5Input source k hk).val)[index] =
    min dart ((radialSourceE5Input source k hk).val.pairing dart) at hindex
  have hmin : dart ∈ pairedDartSelection
      (radialSourceE5Input source k hk)
      (selectedSortedRepresentativeDarts
        (radialSourceE5Input source k hk)
        (radialE5EdgesOfVerticalTiles source k hk verticalTiles)) ↔
      min dart ((radialSourceE5Input source k hk).val.pairing dart) ∈
        selectedSortedRepresentativeDarts
          (radialSourceE5Input source k hk)
          (radialE5EdgesOfVerticalTiles source k hk verticalTiles) := by
    simp [pairedDartSelection]
  rw [hmin]
  rw [← hindex]
  exact hselected.trans
    (radialE5SelectedRepresentative_iff
      source k hk verticalTiles index)

/-- A dart is one of the two ends of its lower paired-edge
representative. -/
theorem planarPottsDart_eq_minPair_or_pair_minPair
    (input : PlanarPottsInput) (dart : Fin input.val.dartCount) :
    dart = min dart (input.val.pairing dart) ∨
      dart = input.val.pairing
        (min dart (input.val.pairing dart)) := by
  by_cases hle : dart ≤ input.val.pairing dart
  · exact Or.inl (min_eq_left hle).symm
  · have hmin : min dart (input.val.pairing dart) =
        input.val.pairing dart := min_eq_right (le_of_not_ge hle)
    right
    rw [hmin, input.property.1.2.1]

/-- Both ends of every retained blue edge have old compact numeric
dart labels after the red-only subdivision. -/
theorem radialE5BlueEdgeEndpoint_old
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (site : Fin source.val.edgeCount × RadialTileSlot k)
    (dart : Fin (radialSourceE5Input source k hk).val.dartCount)
    (hendpoint : dart = radialStretchedBlueRepresentative
        source.val source.property.1 k hk
        (radialSourceJoinedMap_isPlane_of_source
          source.val source.property k hk)
        (pottsE5RedPathLength k source.val.edgeCount - 1) site ∨
      dart = (radialSourceE5Input source k hk).val.pairing
        (radialStretchedBlueRepresentative
          source.val source.property.1 k hk
          (radialSourceJoinedMap_isPlane_of_source
            source.val source.property k hk)
          (pottsE5RedPathLength k source.val.edgeCount - 1) site)) :
    dart.val <
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount := by
  rcases hendpoint with rfl | rfl
  · rw [radialStretchedBlueRepresentative_val]
    exact (radialJoinedBlueEdgeRepresentative
      source.val source.property.1 k hk site).isLt
  · have hpair := radialStretchedBlueRepresentative_pairing
      source.val source.property.1 k hk
      (radialSourceJoinedMap_isPlane_of_source
        source.val source.property k hk)
      (pottsE5RedPathLength k source.val.edgeCount - 1) site
    change (radialSourceE5Input source k hk).val.pairing
      (radialStretchedBlueRepresentative source.val source.property.1
        k hk (radialSourceJoinedMap_isPlane_of_source
          source.val source.property k hk)
        (pottsE5RedPathLength k source.val.edgeCount - 1) site) =
      (radialSourceJoinedRedSubdivisionState source.val source.property.1
        k hk (radialSourceJoinedMap_isPlane_of_source
          source.val source.property k hk)
        (pottsE5RedPathLength k source.val.edgeCount - 1)).oldDart
          ((radialSourceJoinedMap source.val source.property.1 k hk).pairing
            (radialJoinedBlueEdgeRepresentative
              source.val source.property.1 k hk site)) at hpair
    rw [hpair]
    rw [OriginalSeriesState.oldDart_val]
    exact ((radialSourceJoinedMap source.val source.property.1
      k hk).pairing
        (radialJoinedBlueEdgeRepresentative
          source.val source.property.1 k hk site)).isLt

/-- Every appended dart lies on an all-selected red path in the
official E5 output. -/
theorem radialE5OfficialSelectedDart_appended
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount))
    (dart : Fin (radialSourceE5Input source k hk).val.dartCount)
    (hnew : (radialSourceJoinedMap source.val source.property.1
      k hk).dartCount ≤ dart.val) :
    dart ∈ pairedDartSelection (radialSourceE5Input source k hk)
      (selectedSortedRepresentativeDarts
        (radialSourceE5Input source k hk)
        (radialE5EdgesOfVerticalTiles source k hk verticalTiles)) := by
  let representative :=
    min dart ((radialSourceE5Input source k hk).val.pairing dart)
  have hsorted : representative ∈
      planarPottsSortedEdgeRepresentatives
        (radialSourceE5Input source k hk).val :=
    planarPottsMinPair_mem_sorted (radialSourceE5Input source k hk) dart
  have hnoblue : ¬ ∃ site : Fin source.val.edgeCount × RadialTileSlot k,
      representative = radialStretchedBlueRepresentative
        source.val source.property.1 k hk
        (radialSourceJoinedMap_isPlane_of_source
          source.val source.property k hk)
        (pottsE5RedPathLength k source.val.edgeCount - 1) site := by
    rintro ⟨site, hrep⟩
    rcases planarPottsDart_eq_minPair_or_pair_minPair
      (radialSourceE5Input source k hk) dart with hfirst | hsecond
    · have hold := radialE5BlueEdgeEndpoint_old source k hk site dart
        (Or.inl (hfirst.trans hrep))
      omega
    · have hold := radialE5BlueEdgeEndpoint_old source k hk site dart
        (Or.inr (hsecond.trans (congrArg
          (radialSourceE5Input source k hk).val.pairing hrep)))
      omega
  have hred : RadialE5RedRepresentativeOrigin source k hk
      representative := by
    by_contra hnot
    exact hnoblue
      ((radialE5SortedRepresentative_blue_iff_not_redOrigin
        source k hk representative hsorted).mpr hnot)
  exact (radialE5OfficialSelectedDart_iff
    source k hk verticalTiles dart).mpr (Or.inl hred)

/-- A compact dart selected as red or as one end of a chosen blue
edge remains selected in the official red-subdivided map. -/
theorem radialE5OfficialSelectedDart_old_of_compact
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount))
    (dart : Fin (radialSourceJoinedMap source.val source.property.1
      k hk).dartCount)
    (hselected : dart ∈
      radialE5CompactSelectedDarts source k hk verticalTiles) :
    radialE5OldDart source k hk dart ∈
      pairedDartSelection (radialSourceE5Input source k hk)
        (selectedSortedRepresentativeDarts
          (radialSourceE5Input source k hk)
          (radialE5EdgesOfVerticalTiles source k hk verticalTiles)) := by
  have hall : radialE5AllRedPathIndices source k hk ⊆
      radialE5EdgesOfVerticalTiles source k hk verticalTiles := by
    intro index hred
    exact Finset.mem_union.mpr (Or.inl hred)
  obtain hred | ⟨site, hsite, hleft | hright⟩ :=
    (Finset.mem_filter.mp hselected).2
  · exact radialE5OldRedDart_mem_pairedSelection_of_allRed
      source k hk _ hall dart hred
  · subst dart
    have hindex : radialE5BlueEdgeIndex source k hk site ∈
        radialE5EdgesOfVerticalTiles source k hk verticalTiles := by
      exact Finset.mem_union.mpr (Or.inr
        (Finset.mem_image.mpr ⟨site, hsite, rfl⟩))
    have hrep := (pairedDartSelection_sortedRepresentative_iff
      (radialSourceE5Input source k hk)
      (radialE5EdgesOfVerticalTiles source k hk verticalTiles)
      (radialE5BlueEdgeIndex source k hk site)).mpr hindex
    unfold radialE5BlueEdgeIndex radialSourceE5Input at hrep
    rw [radialStretchedBlueSortedIndex_getElem] at hrep
    exact hrep
  · subst dart
    have hindex : radialE5BlueEdgeIndex source k hk site ∈
        radialE5EdgesOfVerticalTiles source k hk verticalTiles := by
      exact Finset.mem_union.mpr (Or.inr
        (Finset.mem_image.mpr ⟨site, hsite, rfl⟩))
    have hrep := (pairedDartSelection_sortedRepresentative_iff
      (radialSourceE5Input source k hk)
      (radialE5EdgesOfVerticalTiles source k hk verticalTiles)
      (radialE5BlueEdgeIndex source k hk site)).mpr hindex
    unfold radialE5BlueEdgeIndex radialSourceE5Input at hrep
    rw [radialStretchedBlueSortedIndex_getElem] at hrep
    have hmate := (pairedDartSelection_pairing_iff
      (radialSourceE5Input source k hk)
      (selectedSortedRepresentativeDarts
        (radialSourceE5Input source k hk)
        (radialE5EdgesOfVerticalTiles source k hk verticalTiles))
      (radialStretchedBlueRepresentative source.val source.property.1
        k hk (radialSourceJoinedMap_isPlane_of_source
          source.val source.property k hk)
        (pottsE5RedPathLength k source.val.edgeCount - 1) site)).mpr hrep
    have hpair := radialStretchedBlueRepresentative_pairing
      source.val source.property.1 k hk
      (radialSourceJoinedMap_isPlane_of_source
        source.val source.property k hk)
      (pottsE5RedPathLength k source.val.edgeCount - 1) site
    change (radialSourceE5Input source k hk).val.pairing
        (radialStretchedBlueRepresentative source.val source.property.1
          k hk (radialSourceJoinedMap_isPlane_of_source
            source.val source.property k hk)
          (pottsE5RedPathLength k source.val.edgeCount - 1) site) =
      radialE5OldDart source k hk
        ((radialSourceJoinedMap source.val source.property.1
          k hk).pairing
            (radialJoinedBlueEdgeRepresentative
              source.val source.property.1 k hk site)) at hpair
    rw [hpair] at hmate
    exact hmate

/-- On an old compact blue dart, the lower public output
representative is the retained lower representative of the same
compact blue edge occurrence. -/
theorem radialE5OldBlueDart_min_representative
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (dart : Fin (radialSourceJoinedMap source.val source.property.1
      k hk).dartCount)
    (hblue : radialSourceJoinedDartIsRed
      source.val source.property.1 k hk dart = false) :
    ∃ site : Fin source.val.edgeCount × RadialTileSlot k,
      min dart ((radialSourceJoinedMap source.val source.property.1
        k hk).pairing dart) =
        radialJoinedBlueEdgeRepresentative
          source.val source.property.1 k hk site ∧
      min (radialE5OldDart source k hk dart)
          ((radialSourceE5Input source k hk).val.pairing
            (radialE5OldDart source k hk dart)) =
        radialStretchedBlueRepresentative
          source.val source.property.1 k hk
          (radialSourceJoinedMap_isPlane_of_source
            source.val source.property k hk)
          (pottsE5RedPathLength k source.val.edgeCount - 1) site := by
  let compact := radialE5CompactInput source k hk
  let rep := min dart (compact.val.pairing dart)
  have hrepBlue : radialSourceJoinedDartIsRed
      source.val source.property.1 k hk rep = false := by
    by_cases hle : dart ≤ compact.val.pairing dart
    · simpa only [rep, min_eq_left hle] using hblue
    · rw [show rep = compact.val.pairing dart from
        min_eq_right (le_of_not_ge hle)]
      change radialSourceJoinedDartIsRed source.val source.property.1
        k hk ((radialSourceJoinedMap source.val source.property.1
          k hk).pairing dart) = false
      rw [radialSourceJoinedDartIsRed_pairing]
      exact hblue
  have hrepSorted : rep ∈ planarPottsSortedEdgeRepresentatives
      (radialSourceJoinedMap source.val source.property.1 k hk) :=
    planarPottsMinPair_mem_sorted compact dart
  obtain ⟨site, hsite⟩ := radialJoinedBlueEdgeRepresentative_covers
    source.val source.property.1 k hk rep hrepSorted hrepBlue
  refine ⟨site, hsite.symm, ?_⟩
  have hpair := radialSourceJoinedRedSubdivision_pairing_blue
    source.val source.property.1 k hk
    (radialSourceJoinedMap_isPlane_of_source
      source.val source.property k hk)
    (pottsE5RedPathLength k source.val.edgeCount - 1) dart hblue
  change (radialSourceE5Input source k hk).val.pairing
      (radialE5OldDart source k hk dart) =
    radialE5OldDart source k hk (compact.val.pairing dart) at hpair
  have hmin :
      min (radialE5OldDart source k hk dart)
        (radialE5OldDart source k hk (compact.val.pairing dart)) =
      radialE5OldDart source k hk rep := by
    by_cases hle : dart ≤ compact.val.pairing dart
    · have hleOld : radialE5OldDart source k hk dart ≤
          radialE5OldDart source k hk (compact.val.pairing dart) := by
        apply Fin.le_def.mpr
        calc
          (radialE5OldDart source k hk dart).val = dart.val :=
            radialE5OldDart_val source k hk dart
          _ ≤ (compact.val.pairing dart).val := Fin.le_def.mp hle
          _ = (radialE5OldDart source k hk
              (compact.val.pairing dart)).val :=
            (radialE5OldDart_val source k hk _).symm
      have hrepEq : rep = dart := min_eq_left hle
      rw [min_eq_left hleOld, hrepEq]
    · have hle' : compact.val.pairing dart ≤ dart := le_of_not_ge hle
      have hleOld : radialE5OldDart source k hk (compact.val.pairing dart) ≤
          radialE5OldDart source k hk dart := by
        apply Fin.le_def.mpr
        calc
          (radialE5OldDart source k hk
              (compact.val.pairing dart)).val =
              (compact.val.pairing dart).val :=
            radialE5OldDart_val source k hk _
          _ ≤ dart.val := Fin.le_def.mp hle'
          _ = (radialE5OldDart source k hk dart).val :=
            (radialE5OldDart_val source k hk dart).symm
      have hrepEq : rep = compact.val.pairing dart :=
        min_eq_right hle'
      rw [min_eq_right hleOld, hrepEq]
  rw [hpair, hmin, ← hsite]
  rfl

/-- An official selected edge incident to an old compact dart comes
from either a compact red edge or a chosen compact blue edge. -/
theorem radialE5CompactSelectedDarts_of_official_old
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount))
    (dart : Fin (radialSourceJoinedMap source.val source.property.1
      k hk).dartCount)
    (hselected : radialE5OldDart source k hk dart ∈
      pairedDartSelection (radialSourceE5Input source k hk)
        (selectedSortedRepresentativeDarts
          (radialSourceE5Input source k hk)
          (radialE5EdgesOfVerticalTiles source k hk verticalTiles))) :
    dart ∈ radialE5CompactSelectedDarts source k hk verticalTiles := by
  cases hcolour : radialSourceJoinedDartIsRed
    source.val source.property.1 k hk dart with
  | true =>
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Or.inl hcolour⟩
  | false =>
      obtain ⟨site, hcompactRep, houtputRep⟩ :=
        radialE5OldBlueDart_min_representative
          source k hk dart hcolour
      have hcases := (radialE5OfficialSelectedDart_iff
        source k hk verticalTiles
        (radialE5OldDart source k hk dart)).mp hselected
      rw [houtputRep] at hcases
      rcases hcases with hred | ⟨chosenSite, hchosen, hrepEq⟩
      · exact False.elim
          ((radialE5BlueRepresentative_not_redOrigin
            source k hk site) hred)
      · have hsiteEq : site = chosenSite := by
          apply radialStretchedBlueRepresentative_injective
            source.val source.property.1 k hk
            (radialSourceJoinedMap_isPlane_of_source
              source.val source.property k hk)
            (pottsE5RedPathLength k source.val.edgeCount - 1)
          exact hrepEq
        have hsiteSelected : site ∈
            radialE5BlueSitesOfVerticalTiles source k verticalTiles := by
          rw [hsiteEq]
          exact hchosen
        rcases planarPottsDart_eq_minPair_or_pair_minPair
          (radialE5CompactInput source k hk) dart with
          hfirst | hsecond
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Or.inr
              ⟨site, hsiteSelected,
                Or.inl (hfirst.trans hcompactRep)⟩⟩
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Or.inr
              ⟨site, hsiteSelected,
                Or.inr (hsecond.trans
                  (congrArg
                    (radialSourceJoinedMap source.val source.property.1
                      k hk).pairing hcompactRep))⟩⟩

/-- The actual red-subdivision schedule always subdivides a dart
already selected as red. -/
theorem radialE5CompactSelectedSchedule
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount)) :
    OriginalSeriesState.SelectedSchedule
      (OriginalSeriesState.initial (radialE5CompactInput source k hk))
      (radialE5CompactSelectedDarts source k hk verticalTiles)
      (radialE5RedSubdivisionSites source k hk) := by
  apply OriginalSeriesState.selectedSchedule_of_sites_selected
  intro site hsite
  exact radialE5CompactSelectedDarts_red_site
    source k hk verticalTiles site hsite

/-- Iterating the selected-edge subdivision recurrence along the
actual red-only E5 schedule gives exactly the paired-dart closure of
the canonical public sorted edge subset. -/
theorem radialE5RunSelectedDarts_eq_official
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount)) :
    OriginalSeriesState.runSelectedDarts
      (OriginalSeriesState.initial (radialE5CompactInput source k hk))
      (radialE5RedSubdivisionSites source k hk)
      (radialE5CompactSelectedDarts source k hk verticalTiles) =
    pairedDartSelection (radialSourceE5Input source k hk)
      (selectedSortedRepresentativeDarts
        (radialSourceE5Input source k hk)
        (radialE5EdgesOfVerticalTiles source k hk verticalTiles)) := by
  ext dart
  by_cases hold : dart.val <
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount
  · let old : Fin (radialSourceJoinedMap
        source.val source.property.1 k hk).dartCount :=
      ⟨dart.val, hold⟩
    have hdart : dart = radialE5OldDart source k hk old := by
      apply Fin.ext
      rw [radialE5OldDart_val]
    rw [hdart]
    have hleft := OriginalSeriesState.runSelectedDarts_oldDart_iff
      (OriginalSeriesState.initial (radialE5CompactInput source k hk))
      (radialE5RedSubdivisionSites source k hk)
      (radialE5CompactSelectedDarts source k hk verticalTiles) old
    have hright : radialE5OldDart source k hk old ∈
        pairedDartSelection (radialSourceE5Input source k hk)
          (selectedSortedRepresentativeDarts
            (radialSourceE5Input source k hk)
            (radialE5EdgesOfVerticalTiles source k hk verticalTiles)) ↔
        old ∈ radialE5CompactSelectedDarts source k hk verticalTiles :=
      ⟨radialE5CompactSelectedDarts_of_official_old
        source k hk verticalTiles old,
       radialE5OfficialSelectedDart_old_of_compact
        source k hk verticalTiles old⟩
    exact hleft.trans hright.symm
  · have hnew :
        (radialSourceJoinedMap source.val source.property.1
          k hk).dartCount ≤ dart.val := Nat.le_of_not_gt hold
    have hleft : dart ∈ OriginalSeriesState.runSelectedDarts
        (OriginalSeriesState.initial (radialE5CompactInput source k hk))
        (radialE5RedSubdivisionSites source k hk)
        (radialE5CompactSelectedDarts source k hk verticalTiles) :=
      OriginalSeriesState.runSelectedDarts_mem_of_initial_dartCount_le
        (OriginalSeriesState.initial (radialE5CompactInput source k hk))
        (radialE5RedSubdivisionSites source k hk)
        (radialE5CompactSelectedDarts source k hk verticalTiles)
        dart hnew
    have hright := radialE5OfficialSelectedDart_appended
      source k hk verticalTiles dart hnew
    exact iff_of_true hleft hright

end Undec.Core.Holant.Problem
