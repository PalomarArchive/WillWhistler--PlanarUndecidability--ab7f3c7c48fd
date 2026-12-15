module

public import Undec.Core.Holant.Problem.PlanarPottsRadialE5OfficialCompactQuotient
public import Undec.Core.Holant.Problem.PlanarPottsRadialChosenCompactCount
public import Undec.Core.Holant.Problem.PlanarPottsRadialChosenSourceSelection

/-!
# Selected circuit count in the official E5 output graph

The red-only subdivision preserves the selected component quotient.
The compact radial count therefore gives the exact count in the
official sorted edge-occurrence graph, including loops and bridges.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source.Permutation
open scoped Classical

/-- The actual selected sorted graph has one circuit for each of the
`k` copies of a source partial-boundary orbit. -/
theorem radialE5OfficialSortedComponentCount
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount)) :
    (planarPottsSortedOccurrenceGraph
      (radialSourceE5Input source k hk)).componentCount
        (radialE5EdgesOfVerticalTiles source k hk verticalTiles) =
      k * orbitCount
        (source.val.rotationPermutation source.property.1 *
          planarPottsPartialPairing source.val source.property.1
            (radialChosenRepresentativeDarts source.val
              (radialE5VerticalRepresentatives source verticalTiles))) := by
  calc
    (planarPottsSortedOccurrenceGraph
      (radialSourceE5Input source k hk)).componentCount
        (radialE5EdgesOfVerticalTiles source k hk verticalTiles) =
      planarPottsSubsetComponentCount (radialE5CompactInput source k hk)
        (radialE5CompactSelectedDarts source k hk verticalTiles) :=
      radialE5OfficialSortedComponentCount_eq_compact
        source k hk verticalTiles
    _ = _ := by
      simpa only [planarPottsSubsetComponentCount,
        Nat.card_eq_fintype_card] using
        radialE5CompactSelectedComponentCount
          source k hk verticalTiles

/-- Euler's pair-removal form of the official selected-circuit count. -/
theorem radialE5OfficialSortedComponentCount_rank
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount)) :
    ((planarPottsSortedOccurrenceGraph
      (radialSourceE5Input source k hk)).componentCount
        (radialE5EdgesOfVerticalTiles source k hk verticalTiles) : ℤ) =
      (k : ℤ) *
        ((source.val.vertexCount : ℤ) -
          2 * (planarPottsSubsetGraphicRank source
            (radialChosenRepresentativeDarts source.val
              (radialE5VerticalRepresentatives source verticalTiles)) : ℤ) +
          ((radialChosenRepresentativeDarts source.val
            (radialE5VerticalRepresentatives source verticalTiles)).card : ℤ)) := by
  rw [radialE5OfficialSortedComponentCount_eq_compact]
  simpa only [planarPottsSubsetComponentCount,
    Nat.card_eq_fintype_card] using
    radialE5CompactSelectedComponentCount_rank
      source k hk verticalTiles

/-- The official selected graph and the source port system in the
physical flow equation have the same number of components. -/
theorem radialE5OfficialSortedComponentCount_sourcePortSystem
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount)) :
    (planarPottsSortedOccurrenceGraph
      (radialSourceE5Input source k hk)).componentCount
        (radialE5EdgesOfVerticalTiles source k hk verticalTiles) =
      (planarPottsSelectedPortSystem source
        (planarPottsSortedSelectedDarts source
          (radialE5SourceSortedSelection source verticalTiles)) k).componentCount := by
  calc
    (planarPottsSortedOccurrenceGraph
      (radialSourceE5Input source k hk)).componentCount
        (radialE5EdgesOfVerticalTiles source k hk verticalTiles) =
      planarPottsSubsetComponentCount (radialE5CompactInput source k hk)
        (radialE5CompactSelectedDarts source k hk verticalTiles) :=
      radialE5OfficialSortedComponentCount_eq_compact
        source k hk verticalTiles
    _ = _ := by
      simpa only [planarPottsSubsetComponentCount,
        Nat.card_eq_fintype_card] using
        radialE5CompactSelectedComponentCount_sourcePortSystem
          source k hk verticalTiles

end Undec.Core.Holant.Problem
