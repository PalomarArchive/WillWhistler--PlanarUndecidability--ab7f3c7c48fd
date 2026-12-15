module

public import Undec.Core.Holant.Problem.PlanarPottsSeriesOutputPolynomial
public import Undec.Core.Holant.Problem.PlanarPottsSelectedGraphQuotient
public import Undec.Core.Holant.Source.PermutationOrbitQuotient

/-!
# Diagonal Tutte rank polynomial on public plane maps

This is separate from `planarPottsQPolynomial q`: there `q` is a fixed
number of spin states, whereas the diagonal Tutte polynomial has a
formal variable `t` in both coordinates. The definitions below use
the standard rank-sum exponent `R + |A| - 2ρ(A)`. A later module
connects the public series writer to the rank-digit algebra.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open EdgeOccurrenceGraph
open Polynomial

/-- The canonical rotation-orbit numbering has exactly the executable
public vertex count. -/
theorem planarPottsCanonicalVertexCount_eq_vertexCount
    (input : PlanarPottsInput) :
    planarPottsCanonicalVertexCount input = input.val.vertexCount := by
  classical
  let rotation := input.val.rotationPermutation input.property.1
  have hcard :
      (canonicalOrbitSeeds rotation).length =
        Nat.card (Permutation.OrbitQuotient rotation) := by
    simpa only [Fintype.card_fin, Nat.card_eq_fintype_card] using
      Fintype.card_congr (canonicalOrbitEquiv rotation)
  change (canonicalOrbitSeeds rotation).length = input.val.vertexCount
  rw [hcard, Permutation.card_orbitQuotient,
    ← input.val.vertexCount_eq_orbitCount input.property.1]

/-- The standard diagonal Tutte subset sum of a finite graph with
named edge occurrences. The rank exponent is written as a single
natural number for use in monic-digit extraction. -/
noncomputable def edgeOccurrenceDiagonalRankPolynomial
    {V E : Type*} [Fintype V] [Fintype E]
    (graph : EdgeOccurrenceGraph V E) : Polynomial ℤ := by
  classical
  exact ∑ selected : Finset E,
    (X - C 1) ^
      (graph.graphicRank Finset.univ + selected.card -
        2 * graph.graphicRank selected)

/-- Public plane-map diagonal rank sum, with the component count
formed directly on the official paired-dart subset relation. -/
noncomputable def planarPottsDiagonalRankPolynomial
    (input : PlanarPottsInput) : Polynomial ℤ := by
  classical
  let representatives := planarPottsEdgeRepresentatives input.val
  let rank : Finset (Fin input.val.dartCount) → ℕ := fun selected =>
    planarPottsCanonicalVertexCount input -
      planarPottsSubsetComponentCount input selected
  exact ∑ selected ∈ representatives.powerset,
    (X - C 1) ^
      (rank representatives + selected.card - 2 * rank selected)

/-- The public rank sum is the graph rank sum on sorted edge
occurrences. Loops and parallel occurrences are retained separately. -/
theorem planarPottsDiagonalRankPolynomial_eq_sortedGraph
    (input : PlanarPottsInput) :
    planarPottsDiagonalRankPolynomial input =
      edgeOccurrenceDiagonalRankPolynomial
        (planarPottsSortedOccurrenceGraph input) := by
  classical
  let graph := planarPottsSortedOccurrenceGraph input
  have hselectedUniv :
      planarPottsSortedSelectedDarts input Finset.univ =
        planarPottsEdgeRepresentatives input.val :=
    planarPottsSortedRepresentative_image_univ input
  have hfull :
      planarPottsSubsetComponentCount input
        (planarPottsEdgeRepresentatives input.val) =
      graph.componentCount Finset.univ := by
    rw [← hselectedUniv]
    exact planarPottsSorted_componentCount_eq_public input Finset.univ
  unfold planarPottsDiagonalRankPolynomial
    edgeOccurrenceDiagonalRankPolynomial
  dsimp only
  rw [planarPottsSortedSelectedDarts_powerset]
  rw [Finset.sum_image]
  · simp only [Finset.powerset_univ]
    apply Finset.sum_congr rfl
    intro selected _
    rw [planarPottsSorted_componentCount_eq_public,
      planarPottsSortedSelectedDarts_card]
    simp only [hfull, graph, EdgeOccurrenceGraph.graphicRank,
      Fintype.card_fin]
  · exact Finset.image_injOn_powerset_of_injOn
      (fun _ _ _ _ heq =>
        planarPottsSortedRepresentative_injective input heq)

/-- The public all-edge series writer has the same diagonal rank
polynomial as the abstract series graph. This is a rank-sum identity,
separate from the fixed-spin-count Fortuin–Kasteleyn theorem. -/
theorem planarPottsDiagonalRankPolynomial_seriesOutput
    (input : PlanarPottsInput) (k : ℕ) :
    planarPottsDiagonalRankPolynomial
        (seriesSubdivideAllPlanarPottsInput input k) =
      edgeOccurrenceDiagonalRankPolynomial
        ((planarPottsSortedOccurrenceGraph input).seriesStretch k) := by
  classical
  let output := seriesSubdivideAllPlanarPottsInput input k
  let graph := (planarPottsSortedOccurrenceGraph input).seriesStretch k
  have hselectedUniv :
      seriesOutputSelectedDarts input k Finset.univ =
        planarPottsEdgeRepresentatives output.val :=
    seriesOutputRepresentative_image_univ input k
  have hfull :
      planarPottsSubsetComponentCount output
        (planarPottsEdgeRepresentatives output.val) =
      graph.componentCount Finset.univ := by
    rw [← hselectedUniv]
    exact seriesOutput_componentCount_eq input k Finset.univ
  have hvertex :
      planarPottsCanonicalVertexCount output =
        Fintype.card
          (SeriesVertex
            (Fin (planarPottsCanonicalVertexCount input))
            (Fin (planarPottsSortedEdgeRepresentatives input.val).length)
            k) := by
    rw [planarPottsCanonicalVertexCount_eq_vertexCount,
      seriesSubdivideAll_vertexCount,
      ← planarPottsCanonicalVertexCount_eq_vertexCount input,
      ← planarPottsSortedEdgeRepresentatives_length]
    simp [SeriesVertex, Fintype.card_sum, Fintype.card_prod]
  dsimp only [output, graph] at hfull hvertex
  unfold planarPottsDiagonalRankPolynomial
    edgeOccurrenceDiagonalRankPolynomial
  dsimp only
  rw [seriesOutputSelectedDarts_powerset]
  rw [Finset.sum_image]
  · simp only [Finset.powerset_univ]
    apply Finset.sum_congr rfl
    intro selected _
    rw [seriesOutput_componentCount_eq,
      seriesOutputSelectedDarts_card, hfull, hvertex]
    rfl
  · exact Finset.image_injOn_powerset_of_injOn
      (fun _ _ _ _ heq =>
        seriesOutputRepresentative_injective input k heq)

end Undec.Core.Holant.Problem
