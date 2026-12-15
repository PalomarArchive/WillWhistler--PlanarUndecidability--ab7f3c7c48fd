module

public import Undec.Core.Holant.Problem.PlanarPottsRadialE5CoefficientEquation
public import Undec.Core.Holant.Problem.PlanarPottsRadialRepresentativeList

/-!
# Source tile order and public sorted edge occurrences

The radial source tile number and the ascending public edge-list
position both enumerate lower pairing darts in increasing numeric
order. This file proves their pointwise agreement and transports
source-edge phase subsets without identifying distinct loop or
parallel edge occurrences.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

/-- The ascending public source representative list is precisely
the lower-dart order used to number radial source tiles. -/
theorem planarPottsSortedEdgeRepresentatives_eq_radialTileOrder
    (source : PlanarPottsInput) :
    planarPottsSortedEdgeRepresentatives source.val =
      List.ofFn (fun tile : Fin source.val.edgeCount =>
        (radialRepresentativeOrderIso source.val source.property.1 tile).val) := by
  let e := radialRepresentativeOrderIso source.val source.property.1
  have hleft : (planarPottsSortedEdgeRepresentatives source.val).SortedLT :=
    Finset.sortedLT_sort (planarPottsEdgeRepresentatives source.val)
  have hright :
      (List.ofFn (fun tile : Fin source.val.edgeCount => (e tile).val)).SortedLT := by
    apply StrictMono.sortedLT_ofFn
    exact (Subtype.strictMono_coe _).comp e.strictMono
  apply hleft.eq_of_mem_iff hright
  intro dart
  simp only [planarPottsSortedEdgeRepresentatives, Finset.mem_sort,
    planarPottsEdgeRepresentatives, Finset.mem_filter,
    Finset.mem_univ, true_and, List.mem_ofFn]
  constructor
  · intro hlow
    refine ⟨e.symm ⟨dart, hlow⟩, ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨dart, hlow⟩)
  · rintro ⟨tile, htile⟩
    have hlow := (e tile).property
    simpa only [← htile] using hlow

/-- At each tile number, the public sorted edge representative is
the very lower dart attached to that radial tile. -/
theorem radialE5SourceSortedIndex_get_tileRepresentative
    (source : PlanarPottsInput)
    (tile : Fin source.val.edgeCount) :
    (planarPottsSortedEdgeRepresentatives source.val)[
      (Fin.castOrderIso
        (radialE5SourceSortedLength_eq_edgeCount source).symm) tile] =
      (radialRepresentativeOrderIso source.val source.property.1 tile).val := by
  simp only [planarPottsSortedEdgeRepresentatives_eq_radialTileOrder source]
  simp

/-- The source-edge tile occurs in the canonical phase subset
exactly when its corresponding public sorted edge position is in the
transported source selection. -/
theorem radialE5SourceSortedIndex_mem_selection_iff
    (source : PlanarPottsInput)
    (verticalTiles : Finset (Fin source.val.edgeCount))
    (tile : Fin source.val.edgeCount) :
    (Fin.castOrderIso
      (radialE5SourceSortedLength_eq_edgeCount source).symm) tile ∈
        radialE5SourceSortedSelection source verticalTiles ↔
      tile ∈ verticalTiles := by
  simp [radialE5SourceSortedSelection]

/-- In the exact source paired-dart selection, the tile's lower dart
is selected if and only if the tile belongs to the phase subset. -/
theorem radialE5SourceTileRepresentative_selected_iff
    (source : PlanarPottsInput)
    (verticalTiles : Finset (Fin source.val.edgeCount))
    (tile : Fin source.val.edgeCount) :
    (radialRepresentativeOrderIso source.val source.property.1 tile).val ∈
        planarPottsSortedSelectedDarts source
          (radialE5SourceSortedSelection source verticalTiles) ↔
      tile ∈ verticalTiles := by
  let index := (Fin.castOrderIso
    (radialE5SourceSortedLength_eq_edgeCount source).symm) tile
  have hget := radialE5SourceSortedIndex_get_tileRepresentative source tile
  rw [← hget]
  have hindex := planarPottsSortedRepresentative_injective source
  constructor
  · intro hselected
    obtain ⟨other, hother, heq⟩ := Finset.mem_image.mp hselected
    have hsame : other = index := hindex heq
    have hmem : index ∈ radialE5SourceSortedSelection source verticalTiles := by
      simpa only [hsame] using hother
    exact (radialE5SourceSortedIndex_mem_selection_iff
      source verticalTiles tile).mp hmem
  · intro htile
    exact Finset.mem_image.mpr
      ⟨index, (radialE5SourceSortedIndex_mem_selection_iff
        source verticalTiles tile).mpr htile, rfl⟩

end Undec.Core.Holant.Problem
