module

public import Undec.Core.Holant.Problem.PlanarPottsRadialChosenCompactCount
public import Undec.Core.Holant.Problem.PlanarPottsRadialE5SourceTileOrder

/-!
# Matching numbered radial phases to source sorted-edge selection

The physical tile number and the public sorted source edge index use
the same ascending lower-dart order.  Consequently the source subset
in the compact circuit theorem is exactly the public selected-dart
set used by the E5 coefficient equation.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation
open scoped Classical

private theorem radialRepresentativeOrderIso_numbering
    (source : PlanarPottsInput)
    (representative : RadialEdgeRepresentative source.val) :
    radialRepresentativeOrderIso source.val source.property.1
      (radialRepresentativeNumbering source.val source.property.1
        representative) = representative := by
  rw [← radialRepresentativeOrderIso_symm_eq]
  exact (radialRepresentativeOrderIso source.val source.property.1).apply_symm_apply
    representative

private theorem radialRepresentativeNumbering_orderIso
    (source : PlanarPottsInput)
    (tile : Fin source.val.edgeCount) :
    radialRepresentativeNumbering source.val source.property.1
      (radialRepresentativeOrderIso source.val source.property.1 tile) =
        tile := by
  rw [← radialRepresentativeOrderIso_symm_eq]
  exact (radialRepresentativeOrderIso source.val source.property.1).symm_apply_apply
    tile

theorem radialE5VerticalRepresentativeDarts_eq_sourceSortedSelection
    (source : PlanarPottsInput)
    (verticalTiles : Finset (Fin source.val.edgeCount)) :
    radialChosenRepresentativeDarts source.val
      (radialE5VerticalRepresentatives source verticalTiles) =
        planarPottsSortedSelectedDarts source
          (radialE5SourceSortedSelection source verticalTiles) := by
  ext dart
  constructor
  · intro hchosen
    obtain ⟨representative, hrep, hdart⟩ :=
      Finset.mem_image.mp hchosen
    have htile := (radialE5VerticalRepresentatives_mem_iff
      source verticalTiles representative).mp hrep
    let tile := radialRepresentativeNumbering
      source.val source.property.1 representative
    have hselected := (radialE5SourceTileRepresentative_selected_iff
      source verticalTiles tile).mpr htile
    have hselected' : representative.val ∈
        planarPottsSortedSelectedDarts source
          (radialE5SourceSortedSelection source verticalTiles) := by
      change (radialRepresentativeOrderIso source.val source.property.1
        (radialRepresentativeNumbering source.val source.property.1
          representative)).val ∈ _ at hselected
      rw [radialRepresentativeOrderIso_numbering source representative]
        at hselected
      exact hselected
    exact hdart ▸ hselected'
  · intro hselected
    obtain ⟨index, hindex, hget⟩ := Finset.mem_image.mp hselected
    let cast := Fin.castOrderIso
      (radialE5SourceSortedLength_eq_edgeCount source).symm
    let tile := cast.symm index
    have hcast : cast tile = index := cast.apply_symm_apply index
    have htile : tile ∈ verticalTiles :=
      (radialE5SourceSortedIndex_mem_selection_iff
        source verticalTiles tile).mp (by
          exact hcast.symm ▸ hindex)
    have hrepresentative :=
      radialE5SourceSortedIndex_get_tileRepresentative source tile
    have hrepresentative' :
        (planarPottsSortedEdgeRepresentatives source.val)[index] =
          (radialRepresentativeOrderIso source.val source.property.1 tile).val := by
      have hgetEq := congrArg
        (fun position : Fin
          (planarPottsSortedEdgeRepresentatives source.val).length =>
          (planarPottsSortedEdgeRepresentatives source.val).get position)
        hcast
      exact hgetEq.symm.trans hrepresentative
    let representative :=
      radialRepresentativeOrderIso source.val source.property.1 tile
    have hrep : representative ∈
        radialE5VerticalRepresentatives source verticalTiles := by
      apply (radialE5VerticalRepresentatives_mem_iff
        source verticalTiles representative).mpr
      rw [radialRepresentativeNumbering_orderIso]
      exact htile
    refine Finset.mem_image.mpr ⟨representative, hrep, ?_⟩
    exact hrepresentative'.symm.trans hget

/-- The compact selected-circuit count is the component count of the
public source port system appearing in the E5 flow equation. -/
theorem radialE5CompactSelectedComponentCount_sourcePortSystem
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount)) :
    Nat.card (Quotient (pottsSubsetSetoid
      (radialE5CompactInput source k hk)
      (radialE5CompactSelectedDarts source k hk verticalTiles))) =
      (planarPottsSelectedPortSystem source
        (planarPottsSortedSelectedDarts source
          (radialE5SourceSortedSelection source verticalTiles)) k).componentCount := by
  have hcount := radialE5CompactSelectedComponentCount
    source k hk verticalTiles
  have hsource := planarPottsSelectedPortSystem_componentCount
    source
    (planarPottsSortedSelectedDarts source
      (radialE5SourceSortedSelection source verticalTiles)) k
  rw [radialE5VerticalRepresentativeDarts_eq_sourceSortedSelection]
    at hcount
  exact hcount.trans hsource.symm

end Undec.Core.Holant.Problem
