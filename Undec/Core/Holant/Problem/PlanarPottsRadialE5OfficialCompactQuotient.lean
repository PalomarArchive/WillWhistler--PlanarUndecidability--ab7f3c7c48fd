module

public import Undec.Core.Holant.Problem.PlanarPottsRadialE5SelectedDartIdentity
public import Undec.Core.Holant.Problem.PlanarPottsIteratedSelectedSeriesQuotient
public import Undec.Core.Holant.Problem.PlanarPottsPairClosureComponents

/-!
# Contract the official E5 red paths to the compact radial map

The selected red-only series schedule preserves the exact component
quotient. Its final selected darts are the paired-dart lift of the
canonical public phase subset, so the quotient comparison is stated
directly on the official output map.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open scoped Classical

noncomputable def radialE5OfficialCompactSelectedComponentEquiv
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount)) :
    Quotient (pottsSubsetSetoid
      (radialSourceE5Input source k hk)
      (pairedDartSelection (radialSourceE5Input source k hk)
        (selectedSortedRepresentativeDarts (radialSourceE5Input source k hk)
          (radialE5EdgesOfVerticalTiles source k hk verticalTiles)))) ≃
    Quotient (pottsSubsetSetoid (radialE5CompactInput source k hk)
      (radialE5CompactSelectedDarts source k hk verticalTiles)) := by
  let state := OriginalSeriesState.initial
    (radialE5CompactInput source k hk)
  let sites := radialE5RedSubdivisionSites source k hk
  let selected := radialE5CompactSelectedDarts source k hk verticalTiles
  have hschedule : OriginalSeriesState.SelectedSchedule state selected sites :=
    radialE5CompactSelectedSchedule source k hk verticalTiles
  have hquotient :=
    OriginalSeriesState.runSelectedComponentEquiv
      state sites selected hschedule
  change
    Quotient (pottsSubsetSetoid (radialSourceE5Input source k hk)
      (OriginalSeriesState.runSelectedDarts
        (OriginalSeriesState.initial (radialE5CompactInput source k hk))
        (radialE5RedSubdivisionSites source k hk)
        (radialE5CompactSelectedDarts source k hk verticalTiles))) ≃
    Quotient (pottsSubsetSetoid (radialE5CompactInput source k hk)
      (radialE5CompactSelectedDarts source k hk verticalTiles)) at hquotient
  simpa only [radialE5RunSelectedDarts_eq_official] using hquotient

theorem radialE5OfficialCompactSelectedComponentCount_eq
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount)) :
    planarPottsSubsetComponentCount
      (radialSourceE5Input source k hk)
      (pairedDartSelection (radialSourceE5Input source k hk)
        (selectedSortedRepresentativeDarts (radialSourceE5Input source k hk)
          (radialE5EdgesOfVerticalTiles source k hk verticalTiles))) =
    planarPottsSubsetComponentCount (radialE5CompactInput source k hk)
      (radialE5CompactSelectedDarts source k hk verticalTiles) := by
  classical
  exact Fintype.card_congr
    (radialE5OfficialCompactSelectedComponentEquiv source k hk verticalTiles)

/-- Component count for the official lower-representative selected
edge subset, with the pairing closure removed. -/
theorem radialE5OfficialCompactSelectedComponentCount_eq_lower
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount)) :
    planarPottsSubsetComponentCount (radialSourceE5Input source k hk)
      (planarPottsSortedSelectedDarts (radialSourceE5Input source k hk)
        (radialE5EdgesOfVerticalTiles source k hk verticalTiles)) =
    planarPottsSubsetComponentCount (radialE5CompactInput source k hk)
      (radialE5CompactSelectedDarts source k hk verticalTiles) := by
  rw [← planarPottsSubsetComponentCount_sortedPairClosure_eq]
  exact radialE5OfficialCompactSelectedComponentCount_eq
    source k hk verticalTiles

/-- The actual sorted edge-occurrence graph and the compact radial
map have equal component counts for the canonical phase selection. -/
theorem radialE5OfficialSortedComponentCount_eq_compact
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount)) :
    (planarPottsSortedOccurrenceGraph
      (radialSourceE5Input source k hk)).componentCount
        (radialE5EdgesOfVerticalTiles source k hk verticalTiles) =
      planarPottsSubsetComponentCount (radialE5CompactInput source k hk)
        (radialE5CompactSelectedDarts source k hk verticalTiles) := by
  calc
    (planarPottsSortedOccurrenceGraph
      (radialSourceE5Input source k hk)).componentCount
        (radialE5EdgesOfVerticalTiles source k hk verticalTiles) =
      planarPottsSubsetComponentCount (radialSourceE5Input source k hk)
        (planarPottsSortedSelectedDarts (radialSourceE5Input source k hk)
          (radialE5EdgesOfVerticalTiles source k hk verticalTiles)) :=
      (planarPottsSorted_componentCount_eq_public
        (radialSourceE5Input source k hk)
        (radialE5EdgesOfVerticalTiles source k hk verticalTiles)).symm
    _ = _ := radialE5OfficialCompactSelectedComponentCount_eq_lower
      source k hk verticalTiles

end Undec.Core.Holant.Problem
