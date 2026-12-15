module

public import Undec.Core.Holant.Problem.PlanarPottsRadialE5PhaseSubset
public import Undec.Core.Holant.Problem.PlanarPottsRadialE5RedPathPairing
public import Undec.Core.Holant.Problem.PlanarPottsRadialE5SelectedPath
public import Undec.Core.Holant.Problem.PlanarPottsRadialE5BlueSelectedSorted
public import Undec.Core.Holant.Problem.PlanarPottsSortedSelectedHalfEdgeDegree
public import Mathlib.Tactic

/-!
# Selected degree at an appended E5 red vertex

Every canonical phase selection contains every red path edge. Both
darts at each appended two-dart red vertex are therefore selected,
and that rotation orbit has exactly two selected endpoint darts.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

theorem radialE5AllRedPathIndices_subset_phaseEdges
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount)) :
    radialE5AllRedPathIndices source k hk ⊆
      radialE5EdgesOfVerticalTiles source k hk verticalTiles := by
  intro index hindex
  exact Finset.mem_union.mpr (Or.inl hindex)

/-- Every named dart along a complete red path belongs to the
paired-dart lift of any canonical phase selection. -/
theorem radialE5RedPathEdgeDart_selected_of_phase
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount))
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (position : Fin (pottsE5RedPathLength k source.val.edgeCount - 1 + 1)) :
    radialE5RedPathEdgeDart source k hk redSite position ∈
      pairedDartSelection (radialSourceE5Input source k hk)
        (selectedSortedRepresentativeDarts (radialSourceE5Input source k hk)
          (radialE5EdgesOfVerticalTiles source k hk verticalTiles)) := by
  have hindex : radialE5RedPathEdgeIndex source k hk redSite position ∈
      radialE5EdgesOfVerticalTiles source k hk verticalTiles := by
    apply radialE5AllRedPathIndices_subset_phaseEdges source k hk verticalTiles
    exact Finset.mem_image.mpr
      ⟨(redSite, position), Finset.mem_univ _, rfl⟩
  apply (radialE5RedPathEdgeDart_selected_iff_representative
    source k hk _ redSite position).mpr
  rw [← radialE5RedPathEdgeIndex_get]
  exact (selectedSortedRepresentativeDarts_get_iff
    (radialSourceE5Input source k hk)
    (radialE5EdgesOfVerticalTiles source k hk verticalTiles)
    (radialE5RedPathEdgeIndex source k hk redSite position)).mpr hindex

theorem radialE5RedBlockLeaf_selected_of_phase
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount))
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (step : Fin (pottsE5RedPathLength k source.val.edgeCount - 1)) :
    radialE5RedBlockLeaf source k hk redSite step ∈
      pairedDartSelection (radialSourceE5Input source k hk)
        (selectedSortedRepresentativeDarts (radialSourceE5Input source k hk)
          (radialE5EdgesOfVerticalTiles source k hk verticalTiles)) := by
  simpa only [radialE5RedPathEdgeDart_beforeLast] using
    radialE5RedPathEdgeDart_selected_of_phase source k hk verticalTiles
      redSite step.castSucc

theorem radialE5RedBlockRoot_selected_of_phase
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount))
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (step : Fin (pottsE5RedPathLength k source.val.edgeCount - 1)) :
    radialE5RedBlockRoot source k hk redSite step ∈
      pairedDartSelection (radialSourceE5Input source k hk)
        (selectedSortedRepresentativeDarts (radialSourceE5Input source k hk)
          (radialE5EdgesOfVerticalTiles source k hk verticalTiles)) := by
  let extra := pottsE5RedPathLength k source.val.edgeCount - 1
  let output := radialSourceE5Input source k hk
  let selected := selectedSortedRepresentativeDarts output
    (radialE5EdgesOfVerticalTiles source k hk verticalTiles)
  by_cases hnext : step.val + 1 < extra
  · have hleaf := radialE5RedBlockLeaf_selected_of_phase source k hk
      verticalTiles redSite ⟨step.val + 1, hnext⟩
    rw [← radialE5RedBlockRoot_pairing_nextLeaf source k hk redSite
      step hnext] at hleaf
    exact (pairedDartSelection_pairing_iff output selected
      (radialE5RedBlockRoot source k hk redSite step)).mp hleaf
  · have hstep : step =
        (⟨extra - 1, by
          have hp := radialE5RedExtra_pos source k hk
          omega⟩ : Fin extra) := by
      apply Fin.ext
      have hlt := step.isLt
      change step.val = extra - 1
      omega
    rw [hstep]
    have hlast := radialE5RedPathEdgeDart_selected_of_phase
      source k hk verticalTiles redSite (Fin.last extra)
    simpa only [extra, radialE5RedPathEdgeDart_last] using hlast

/-- The rotation orbit of any new red vertex has precisely two
selected endpoint darts in a canonical phase term. -/
theorem radialE5RedBlock_selectedOrbit_card_two
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount))
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (step : Fin (pottsE5RedPathLength k source.val.edgeCount - 1)) :
    ((pairedDartSelection (radialSourceE5Input source k hk)
        (selectedSortedRepresentativeDarts (radialSourceE5Input source k hk)
          (radialE5EdgesOfVerticalTiles source k hk verticalTiles))).filter
      (fun dart => canonicalOrbitIndex
        ((radialSourceE5Input source k hk).val.rotationPermutation
          (radialSourceE5Input source k hk).property.1) dart =
        canonicalOrbitIndex
          ((radialSourceE5Input source k hk).val.rotationPermutation
            (radialSourceE5Input source k hk).property.1)
          (radialE5RedBlockRoot source k hk redSite step))).card = 2 := by
  classical
  let root := radialE5RedBlockRoot source k hk redSite step
  let leaf := radialE5RedBlockLeaf source k hk redSite step
  let output := radialSourceE5Input source k hk
  let selected := pairedDartSelection output
    (selectedSortedRepresentativeDarts output
      (radialE5EdgesOfVerticalTiles source k hk verticalTiles))
  have hroot : root ∈ selected :=
    radialE5RedBlockRoot_selected_of_phase source k hk verticalTiles
      redSite step
  have hleaf : leaf ∈ selected :=
    radialE5RedBlockLeaf_selected_of_phase source k hk verticalTiles
      redSite step
  have hfilter : selected.filter (fun dart =>
      canonicalOrbitIndex (output.val.rotationPermutation output.property.1)
        dart =
      canonicalOrbitIndex (output.val.rotationPermutation output.property.1)
        root) = {root, leaf} := by
    ext dart
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    have horbit :
        canonicalOrbitIndex
          (output.val.rotationPermutation output.property.1) dart =
        canonicalOrbitIndex
          (output.val.rotationPermutation output.property.1) root ↔
          dart = root ∨ dart = leaf := by
      simpa only [output, root, leaf] using
        (radialE5RedBlock_orbit_iff source k hk redSite step dart)
    rw [horbit]
    constructor
    · exact And.right
    · rintro (rfl | rfl)
      · exact ⟨hroot, Or.inl rfl⟩
      · exact ⟨hleaf, Or.inr rfl⟩
  rw [hfilter]
  have hne : root ≠ leaf :=
    radialE5RedBlock_root_ne_leaf source k hk redSite step
  simp [hne]

/-- Every appended red vertex has selected edge-end degree two in the
actual sorted occurrence graph. -/
theorem radialE5RedBlock_selectedHalfEdgeDegree_two
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount))
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (step : Fin (pottsE5RedPathLength k source.val.edgeCount - 1)) :
    (planarPottsSortedOccurrenceGraph (radialSourceE5Input source k hk)).selectedHalfEdgeDegree
      (radialE5EdgesOfVerticalTiles source k hk verticalTiles)
      (canonicalOrbitIndex
        ((radialSourceE5Input source k hk).val.rotationPermutation
          (radialSourceE5Input source k hk).property.1)
        (radialE5RedBlockRoot source k hk redSite step)) = 2 := by
  let output := radialSourceE5Input source k hk
  let selected := radialE5EdgesOfVerticalTiles source k hk verticalTiles
  let vertex := canonicalOrbitIndex
    (output.val.rotationPermutation output.property.1)
    (radialE5RedBlockRoot source k hk redSite step)
  change (planarPottsSortedOccurrenceGraph output).selectedHalfEdgeDegree
    selected vertex = 2
  exact (planarPottsSorted_selectedHalfEdgeDegree_eq_pairedDartFilter_card
    output selected vertex).trans (by
      simpa only [output, selected, vertex] using
        radialE5RedBlock_selectedOrbit_card_two source k hk
          verticalTiles redSite step)

end Undec.Core.Holant.Problem
