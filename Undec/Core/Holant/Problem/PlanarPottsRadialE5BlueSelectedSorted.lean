module

public import Undec.Core.Holant.Problem.PlanarPottsRadialE5BlueVertexSelection

/-!
# Selected blue darts and final sorted edge indices

The public selected-edge set is indexed by positions in the final
sorted representative list. Taking paired-dart closure turns that set
into the physical dart selection used at E5 vertices.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

/-- Map a set of sorted public edge positions to its representative
darts. -/
noncomputable def selectedSortedRepresentativeDarts
    (input : PlanarPottsInput)
    (selected : Finset
      (Fin (planarPottsSortedEdgeRepresentatives input.val).length)) :
    Finset (Fin input.val.dartCount) :=
  selected.image fun index =>
    (planarPottsSortedEdgeRepresentatives input.val)[index]

/-- The paired-dart closure selects a lower representative exactly
when its public sorted edge index is selected. -/
theorem pairedDartSelection_sortedRepresentative_iff
    (input : PlanarPottsInput)
    (selected : Finset
      (Fin (planarPottsSortedEdgeRepresentatives input.val).length))
    (index : Fin (planarPottsSortedEdgeRepresentatives input.val).length) :
    (planarPottsSortedEdgeRepresentatives input.val)[index] ∈
        pairedDartSelection input
          (selectedSortedRepresentativeDarts input selected) ↔
      index ∈ selected := by
  let dart := (planarPottsSortedEdgeRepresentatives input.val)[index]
  have hmem : dart ∈ planarPottsSortedEdgeRepresentatives input.val :=
    List.getElem_mem index.isLt
  have hlower : dart < input.val.pairing dart := by
    rw [planarPottsSortedEdgeRepresentatives, Finset.mem_sort] at hmem
    simpa [planarPottsEdgeRepresentatives] using hmem
  have hnodup :
      (planarPottsSortedEdgeRepresentatives input.val).Nodup :=
    Finset.sort_nodup (planarPottsEdgeRepresentatives input.val) (· ≤ ·)
  simp only [pairedDartSelection, Finset.mem_filter,
    Finset.mem_univ, true_and]
  change min dart (input.val.pairing dart) ∈
      selectedSortedRepresentativeDarts input selected ↔ index ∈ selected
  rw [min_eq_left (le_of_lt hlower)]
  constructor
  · intro hselected
    obtain ⟨other, hother, heq⟩ := Finset.mem_image.mp hselected
    have hindex : other = index :=
      hnodup.get_inj_iff.mp heq
    simpa only [hindex] using hother
  · intro hselected
    exact Finset.mem_image.mpr ⟨index, hselected, rfl⟩

/-- A representative dart occurs in the image of selected sorted
positions exactly when its own position is selected. -/
theorem selectedSortedRepresentativeDarts_get_iff
    (input : PlanarPottsInput)
    (selected : Finset
      (Fin (planarPottsSortedEdgeRepresentatives input.val).length))
    (index : Fin (planarPottsSortedEdgeRepresentatives input.val).length) :
    (planarPottsSortedEdgeRepresentatives input.val)[index] ∈
        selectedSortedRepresentativeDarts input selected ↔
      index ∈ selected := by
  have hnodup :
      (planarPottsSortedEdgeRepresentatives input.val).Nodup :=
    Finset.sort_nodup (planarPottsEdgeRepresentatives input.val) (· ≤ ·)
  constructor
  · intro hselected
    obtain ⟨other, hother, heq⟩ := Finset.mem_image.mp hselected
    have hindex : other = index := hnodup.get_inj_iff.mp heq
    simpa only [hindex] using hother
  · intro hselected
    exact Finset.mem_image.mpr ⟨index, hselected, rfl⟩

/-- A lower representative of an involutive paired edge is the
minimum of its two darts in either orientation. -/
private theorem lowerRepresentative_eq_min
    {n : ℕ} (pairing : Fin n → Fin n)
    (hinvolutive : ∀ dart, pairing (pairing dart) = dart)
    (representative dart : Fin n)
    (hlower : representative < pairing representative)
    (hpair : representative = dart ∨ representative = pairing dart) :
    min dart (pairing dart) = representative := by
  rcases hpair with h | h
  · subst representative
    exact min_eq_left (le_of_lt hlower)
  · subst representative
    rw [hinvolutive] at hlower
    exact min_eq_right (le_of_lt hlower)

/-- In the final red-subdivided map, the retained blue representative
is one of the two darts of its outgoing physical blue edge. -/
theorem radialStretchedBlueRepresentative_eq_out_or_pair
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (hplane : (radialSourceJoinedMap code hwell k hk).IsPlane)
    (extra : ℕ)
    (site : Fin code.edgeCount × RadialTileSlot k) :
    let state := radialSourceJoinedRedSubdivisionState
      code hwell k hk hplane extra
    let out := state.oldDart
      (radialJoinedBlueSlotDart code hwell k hk site.1 site.2 0)
    radialStretchedBlueRepresentative code hwell k hk hplane extra site = out ∨
      radialStretchedBlueRepresentative code hwell k hk hplane extra site =
        state.input.val.pairing out := by
  let state := radialSourceJoinedRedSubdivisionState
    code hwell k hk hplane extra
  let joined := radialSourceJoinedMap code hwell k hk
  let compactOut := radialJoinedBlueSlotDart
    code hwell k hk site.1 site.2 0
  let compactRep := radialJoinedBlueEdgeRepresentative code hwell k hk site
  have hblueOut : radialSourceJoinedDartIsRed
      code hwell k hk compactOut = false := by
    have hnot : radialSourceJoinedDartIsRed
        code hwell k hk compactOut ≠ true := by
      intro hred
      have hmode := (radialSourceJoinedMap_main_red_iff
        code hwell k hk site.1
        ((radialTileVertexLabelEquiv k hk).symm site.2) 0).mp hred
      norm_num at hmode
    cases h : radialSourceJoinedDartIsRed code hwell k hk compactOut
    · rfl
    · exact False.elim (hnot h)
  have hpair := radialSourceJoinedRedSubdivision_pairing_blue
    code hwell k hk hplane extra compactOut hblueOut
  change state.input.val.pairing (state.oldDart compactOut) =
    state.oldDart (joined.pairing compactOut) at hpair
  have hcompact : compactRep = compactOut ∨
      compactRep = joined.pairing compactOut := by
    unfold compactRep radialJoinedBlueEdgeRepresentative
    by_cases hlt : compactOut < joined.pairing compactOut
    · exact Or.inl (by simp [compactOut, joined, hlt])
    · exact Or.inr (by simp [compactOut, joined, hlt])
  rcases hcompact with h | h
  · exact Or.inl (congrArg state.oldDart h)
  · right
    change state.oldDart compactRep =
      state.input.val.pairing (state.oldDart compactOut)
    rw [hpair]
    exact congrArg state.oldDart h

/-- The final blue-edge representative is the minimum of the two
darts of the outgoing physical blue edge. -/
theorem radialStretchedBlueRepresentative_eq_min_out
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (hplane : (radialSourceJoinedMap code hwell k hk).IsPlane)
    (extra : ℕ)
    (site : Fin code.edgeCount × RadialTileSlot k) :
    let state := radialSourceJoinedRedSubdivisionState
      code hwell k hk hplane extra
    let out := state.oldDart
      (radialJoinedBlueSlotDart code hwell k hk site.1 site.2 0)
    min out (state.input.val.pairing out) =
      radialStretchedBlueRepresentative code hwell k hk hplane extra site := by
  let state := radialSourceJoinedRedSubdivisionState
    code hwell k hk hplane extra
  let out := state.oldDart
    (radialJoinedBlueSlotDart code hwell k hk site.1 site.2 0)
  exact lowerRepresentative_eq_min state.input.val.pairing
    state.input.property.1.2.1
    (radialStretchedBlueRepresentative code hwell k hk hplane extra site)
    out
    (radialStretchedBlueRepresentative_lt_pairing
      code hwell k hk hplane extra site)
    (radialStretchedBlueRepresentative_eq_out_or_pair
      code hwell k hk hplane extra site)

/-- The incoming blue dart at one old trivalent vertex pairs to the
outgoing dart of the predecessor slot, even after red subdivision. -/
theorem radialStretchedBlueDart_pairing_in
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (hplane : (radialSourceJoinedMap code hwell k hk).IsPlane)
    (extra : ℕ)
    (tile : Fin code.edgeCount) (slot : RadialTileSlot k) :
    let state := radialSourceJoinedRedSubdivisionState
      code hwell k hk hplane extra
    state.input.val.pairing
        (state.oldDart
          (radialJoinedBlueSlotDart code hwell k hk tile slot 1)) =
      state.oldDart
        (radialJoinedBlueSlotDart code hwell k hk tile
          ((radialTileFinalPerm k hk).symm slot) 0) := by
  let state := radialSourceJoinedRedSubdivisionState
    code hwell k hk hplane extra
  let incoming := radialJoinedBlueSlotDart
    code hwell k hk tile slot 1
  have hblueIn : radialSourceJoinedDartIsRed
      code hwell k hk incoming = false := by
    have hnot : radialSourceJoinedDartIsRed
        code hwell k hk incoming ≠ true := by
      intro hred
      have hmode := (radialSourceJoinedMap_main_red_iff
        code hwell k hk tile
        ((radialTileVertexLabelEquiv k hk).symm slot) 1).mp hred
      norm_num at hmode
    cases h : radialSourceJoinedDartIsRed code hwell k hk incoming
    · rfl
    · exact False.elim (hnot h)
  have hpair := radialSourceJoinedRedSubdivision_pairing_blue
    code hwell k hk hplane extra incoming hblueIn
  change state.input.val.pairing (state.oldDart incoming) =
    state.oldDart ((radialSourceJoinedMap code hwell k hk).pairing incoming)
    at hpair
  rw [radialSourceJoinedMap_pairing_blue_in] at hpair
  exact hpair

/-- Selection of the physical outgoing blue dart is selection of its
final sorted public edge position. -/
theorem radialStretchedBlueOut_selected_iff
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (hplane : (radialSourceJoinedMap code hwell k hk).IsPlane)
    (extra : ℕ)
    (selected : Finset (Fin (planarPottsSortedEdgeRepresentatives
      (radialSourceJoinedRedSubdivisionInput
        code hwell k hk hplane extra).val).length))
    (site : Fin code.edgeCount × RadialTileSlot k) :
    let input := radialSourceJoinedRedSubdivisionInput
      code hwell k hk hplane extra
    let state := radialSourceJoinedRedSubdivisionState
      code hwell k hk hplane extra
    state.oldDart
        (radialJoinedBlueSlotDart code hwell k hk site.1 site.2 0) ∈
          pairedDartSelection input
            (selectedSortedRepresentativeDarts input selected) ↔
      radialStretchedBlueSortedIndex
        code hwell k hk hplane extra site ∈ selected := by
  let state := radialSourceJoinedRedSubdivisionState
    code hwell k hk hplane extra
  let input := state.input
  let out := state.oldDart
    (radialJoinedBlueSlotDart code hwell k hk site.1 site.2 0)
  let index := radialStretchedBlueSortedIndex
    code hwell k hk hplane extra site
  have hmin := radialStretchedBlueRepresentative_eq_min_out
    code hwell k hk hplane extra site
  change min out (input.val.pairing out) =
    radialStretchedBlueRepresentative
      code hwell k hk hplane extra site at hmin
  have hget := radialStretchedBlueSortedIndex_getElem
    code hwell k hk hplane extra site
  change (planarPottsSortedEdgeRepresentatives input.val)[index] =
    radialStretchedBlueRepresentative
      code hwell k hk hplane extra site at hget
  have hclosure : out ∈ pairedDartSelection input
        (selectedSortedRepresentativeDarts input selected) ↔
      min out (input.val.pairing out) ∈
        selectedSortedRepresentativeDarts input selected := by
    change out ∈ (Finset.univ.filter fun dart : Fin input.val.dartCount =>
      min dart (input.val.pairing dart) ∈
        selectedSortedRepresentativeDarts input selected) ↔ _
    simp
  have hraw : min out (input.val.pairing out) ∈
        selectedSortedRepresentativeDarts input selected ↔
      index ∈ selected := by
    rw [hmin, ← hget]
    exact selectedSortedRepresentativeDarts_get_iff input selected index
  change out ∈ pairedDartSelection input
      (selectedSortedRepresentativeDarts input selected) ↔ index ∈ selected
  exact hclosure.trans hraw

/-- Selection of the physical incoming blue dart is selection of the
predecessor's outgoing edge in the final sorted list. -/
theorem radialStretchedBlueIn_selected_iff
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (hplane : (radialSourceJoinedMap code hwell k hk).IsPlane)
    (extra : ℕ)
    (selected : Finset (Fin (planarPottsSortedEdgeRepresentatives
      (radialSourceJoinedRedSubdivisionInput
        code hwell k hk hplane extra).val).length))
    (tile : Fin code.edgeCount) (slot : RadialTileSlot k) :
    let input := radialSourceJoinedRedSubdivisionInput
      code hwell k hk hplane extra
    let state := radialSourceJoinedRedSubdivisionState
      code hwell k hk hplane extra
    state.oldDart
        (radialJoinedBlueSlotDart code hwell k hk tile slot 1) ∈
          pairedDartSelection input
            (selectedSortedRepresentativeDarts input selected) ↔
      radialStretchedBlueSortedIndex code hwell k hk hplane extra
        (tile, (radialTileFinalPerm k hk).symm slot) ∈ selected := by
  let state := radialSourceJoinedRedSubdivisionState
    code hwell k hk hplane extra
  let input := state.input
  let incoming := radialJoinedBlueSlotDart
    code hwell k hk tile slot 1
  let previous := (radialTileFinalPerm k hk).symm slot
  have hpair := radialStretchedBlueDart_pairing_in
    code hwell k hk hplane extra tile slot
  change input.val.pairing (state.oldDart incoming) =
    state.oldDart
      (radialJoinedBlueSlotDart code hwell k hk tile previous 0) at hpair
  have hclosure := pairedDartSelection_pairing_iff input
    (selectedSortedRepresentativeDarts input selected)
    (state.oldDart incoming)
  rw [hpair] at hclosure
  have hout := radialStretchedBlueOut_selected_iff
    code hwell k hk hplane extra selected (tile, previous)
  change state.oldDart
      (radialJoinedBlueSlotDart code hwell k hk tile previous 0) ∈
        pairedDartSelection input
          (selectedSortedRepresentativeDarts input selected) ↔
      radialStretchedBlueSortedIndex code hwell k hk hplane extra
        (tile, previous) ∈ selected at hout
  exact hclosure.symm.trans hout

/-- Blue tile slots selected by an arbitrary set of final public
sorted edge positions. Red positions in the input set are ignored. -/
noncomputable def radialE5SelectedBlueSites
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (selected : Finset (Fin (planarPottsSortedEdgeRepresentatives
      (radialSourceE5Input source k hk).val).length)) :
    Finset (Fin source.val.edgeCount × RadialTileSlot k) :=
  Finset.univ.filter fun site =>
    radialStretchedBlueSortedIndex source.val source.property.1 k hk
      (radialSourceJoinedMap_isPlane_of_source
        source.val source.property k hk)
      (pottsE5RedPathLength k source.val.edgeCount - 1) site ∈ selected

/-- The actual paired-dart selection on the public E5 input supplies
the blue-site membership hypotheses of the physical degree lemma. -/
theorem radialE5BlueLocalSelectedDegree_ne_one_of_sorted_selection
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (selected : Finset (Fin (planarPottsSortedEdgeRepresentatives
      (radialSourceE5Input source k hk).val).length))
    (tile : Fin source.val.edgeCount) (slot : RadialTileSlot k)
    (hred : radialE5BlueMainDart source k hk tile slot 2 ∈
      pairedDartSelection (radialSourceE5Input source k hk)
        (selectedSortedRepresentativeDarts
          (radialSourceE5Input source k hk) selected))
    (hno : ¬ HasSelectedDartDegreeOneAt
      (radialSourceE5Input source k hk)
      (pairedDartSelection (radialSourceE5Input source k hk)
        (selectedSortedRepresentativeDarts
          (radialSourceE5Input source k hk) selected))
      (radialE5BlueMainDart source k hk tile slot 0)) :
    radialBlueLocalSelectedDegree k hk
      (radialJoinedSelectedBlueAtTile source.val k
        (radialE5SelectedBlueSites source k hk selected) tile) slot ≠ 1 := by
  let input := radialSourceE5Input source k hk
  let selectedDarts := pairedDartSelection input
    (selectedSortedRepresentativeDarts input selected)
  let selectedSites := radialE5SelectedBlueSites source k hk selected
  let hplane := radialSourceJoinedMap_isPlane_of_source
    source.val source.property k hk
  let extra := pottsE5RedPathLength k source.val.edgeCount - 1
  have hout0 := radialStretchedBlueOut_selected_iff
    source.val source.property.1 k hk hplane extra selected (tile, slot)
  change radialE5BlueMainDart source k hk tile slot 0 ∈
      selectedDarts ↔
    radialStretchedBlueSortedIndex source.val source.property.1
      k hk hplane extra (tile, slot) ∈ selected at hout0
  have hout : radialE5BlueMainDart source k hk tile slot 0 ∈
      selectedDarts ↔ (tile, slot) ∈ selectedSites := by
    simpa [selectedSites, radialE5SelectedBlueSites] using hout0
  have hin0 := radialStretchedBlueIn_selected_iff
    source.val source.property.1 k hk hplane extra selected tile slot
  change radialE5BlueMainDart source k hk tile slot 1 ∈
      selectedDarts ↔
    radialStretchedBlueSortedIndex source.val source.property.1
      k hk hplane extra
        (tile, (radialTileFinalPerm k hk).symm slot) ∈ selected at hin0
  have hin : radialE5BlueMainDart source k hk tile slot 1 ∈
      selectedDarts ↔
    (tile, (radialTileFinalPerm k hk).symm slot) ∈ selectedSites := by
    simpa [selectedSites, radialE5SelectedBlueSites] using hin0
  exact radialE5BlueLocalSelectedDegree_ne_one_of_physical
    source k hk selectedSites selectedDarts tile slot hred hno hout hin

end Undec.Core.Holant.Problem
