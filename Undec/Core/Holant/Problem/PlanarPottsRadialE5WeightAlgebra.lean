module

public import Undec.Core.Holant.Problem.PlanarPottsPartialBoundaryRank
public import Undec.Core.Holant.Problem.PlanarPottsDiagonalRankPolynomial
public import Undec.Core.Holant.Problem.PlanarPottsFlowDegreeOne
public import Undec.Core.Holant.Problem.PlanarPottsPartialBoundaryMatching
public import Undec.Core.Holant.Problem.FiniteMultigraphGraphicRankBounds
public import Mathlib.Tactic

/-!
# Boundary-orbit weights and the diagonal rank polynomial

This is the algebraic part of the radial coefficient identity. It
identifies the sum of one `q−1` weight per selected boundary circuit
with the normalized diagonal rank polynomial. The identification of
those abstract circuits with physical selected radial edges is separate.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source.Permutation
open Polynomial
open scoped Classical

theorem edgeOccurrenceDiagonalRankPolynomial_eval_power
    {V E : Type*} [Fintype V] [Fintype E]
    (graph : EdgeOccurrenceGraph V E) (base : ℚ) (k : ℕ) :
    ((edgeOccurrenceDiagonalRankPolynomial graph).map
      (Int.castRingHom ℚ)).eval (1 + base ^ k) =
      ∑ selected : Finset E,
        base ^ (k * (graph.graphicRank Finset.univ + selected.card -
          2 * graph.graphicRank selected)) := by
  classical
  unfold edgeOccurrenceDiagonalRankPolynomial
  rw [Polynomial.map_sum, Polynomial.eval_finsetSum]
  simp [pow_mul]

/-- The public boundary-orbit subset sum is the normalized diagonal
rank polynomial at the radial interpolation node. -/
theorem planarPottsBoundaryWeightSum_eq_diagonal
    (input : PlanarPottsInput) (base : ℚ) (k : ℕ) :
    (∑ selected : Finset
        (Fin (planarPottsSortedEdgeRepresentatives input.val).length),
      base ^ (k * orbitCount
        (input.val.rotationPermutation input.property.1 *
          planarPottsPartialPairing input.val input.property.1
            (planarPottsSortedSelectedDarts input selected)))) =
      base ^ (k * (input.val.vertexCount -
        planarPottsSubsetGraphicRank input
          (planarPottsEdgeRepresentatives input.val))) *
        ((planarPottsDiagonalRankPolynomial input).map
          (Int.castRingHom ℚ)).eval (1 + base ^ k) := by
  classical
  let graph := planarPottsSortedOccurrenceGraph input
  have hfullDarts :
      planarPottsSortedSelectedDarts input Finset.univ =
        planarPottsEdgeRepresentatives input.val :=
    planarPottsSortedRepresentative_image_univ input
  have hfullRank :
      graph.graphicRank Finset.univ =
        planarPottsSubsetGraphicRank input
          (planarPottsEdgeRepresentatives input.val) := by
    simpa only [graph, hfullDarts] using
      planarPottsSorted_graphicRank_eq_public input Finset.univ
  rw [planarPottsDiagonalRankPolynomial_eq_sortedGraph,
    edgeOccurrenceDiagonalRankPolynomial_eval_power]
  rw [← hfullRank, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro selected _
  have hselected :
      planarPottsSortedSelectedDarts input selected ⊆
        planarPottsEdgeRepresentatives input.val := by
    rw [← hfullDarts]
    exact Finset.image_mono _ (Finset.subset_univ selected)
  have horbit := planarPottsPartialBoundaryOrbitCount_rank
    input (planarPottsSortedSelectedDarts input selected) hselected
  rw [← planarPottsSorted_graphicRank_eq_public input selected,
    planarPottsSortedSelectedDarts_card] at horbit
  have hfullLe : graph.graphicRank Finset.univ ≤
      input.val.vertexCount := by
    rw [hfullRank]
    exact Nat.sub_le _ _
  have hdiag :
      2 * graph.graphicRank selected ≤
        graph.graphicRank Finset.univ + selected.card :=
    graph.graphicRank_diagonalBound selected
  have hexponent :
      orbitCount
        (input.val.rotationPermutation input.property.1 *
          planarPottsPartialPairing input.val input.property.1
            (planarPottsSortedSelectedDarts input selected)) =
        (input.val.vertexCount - graph.graphicRank Finset.univ) +
          (graph.graphicRank Finset.univ + selected.card -
            2 * graph.graphicRank selected) := by
    dsimp only [graph] at hdiag hfullLe ⊢
    omega
  rw [hexponent, mul_add, pow_add, pow_mul]

/-- The same sum indexed by the exact two-matching port system used
for the radial tile gluing. -/
theorem planarPottsPortWeightSum_eq_diagonal
    (input : PlanarPottsInput) (base : ℚ) (k : ℕ) :
    (∑ selected : Finset
        (Fin (planarPottsSortedEdgeRepresentatives input.val).length),
      base ^ (planarPottsSelectedPortSystem input
        (planarPottsSortedSelectedDarts input selected) k).componentCount) =
      base ^ (k * (input.val.vertexCount -
        planarPottsSubsetGraphicRank input
          (planarPottsEdgeRepresentatives input.val))) *
        ((planarPottsDiagonalRankPolynomial input).map
          (Int.castRingHom ℚ)).eval (1 + base ^ k) := by
  simpa only [planarPottsSelectedPortSystem_componentCount] using
    planarPottsBoundaryWeightSum_eq_diagonal input base k

/-- Cast the integral circuit weight sum to the fixed rational
presentation used by the E5 coefficient recovery program. -/
theorem planarPottsPortWeightSum_intCast_eq_diagonal
    (input : PlanarPottsInput) (base : ℤ) (k : ℕ) :
    ((∑ selected : Finset
        (Fin (planarPottsSortedEdgeRepresentatives input.val).length),
      base ^ (planarPottsSelectedPortSystem input
        (planarPottsSortedSelectedDarts input selected) k).componentCount : ℤ) : ℚ) =
      (base : ℚ) ^ (k * (input.val.vertexCount -
        planarPottsSubsetGraphicRank input
          (planarPottsEdgeRepresentatives input.val))) *
        ((planarPottsDiagonalRankPolynomial input).map
          (Int.castRingHom ℚ)).eval (1 + (base : ℚ) ^ k) := by
  simpa only [Int.cast_sum, Int.cast_pow] using
    planarPottsPortWeightSum_eq_diagonal input (base : ℚ) k

/-- The circuit weight at a fixed positive colour count, in the
same rational coordinates as the public interpolation target. -/
theorem planarPottsPortWeightSum_fixedQ_eq_diagonal
    (input : PlanarPottsInput) (q k : ℕ) :
    ((∑ selected : Finset
        (Fin (planarPottsSortedEdgeRepresentatives input.val).length),
      ((q : ℤ) - 1) ^ (planarPottsSelectedPortSystem input
        (planarPottsSortedSelectedDarts input selected) k).componentCount : ℤ) : ℚ) =
      ((q : ℚ) - 1) ^ (k * (input.val.vertexCount -
        planarPottsSubsetGraphicRank input
          (planarPottsEdgeRepresentatives input.val))) *
        ((planarPottsDiagonalRankPolynomial input).map
          (Int.castRingHom ℚ)).eval (1 + ((q : ℚ) - 1) ^ k) := by
  simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_one] using
    planarPottsPortWeightSum_intCast_eq_diagonal input ((q : ℤ) - 1) k

end Undec.Core.Holant.Problem
