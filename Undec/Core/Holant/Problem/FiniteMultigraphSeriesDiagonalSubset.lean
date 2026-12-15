module

public import Undec.Core.Holant.Problem.FiniteMultigraphSeriesDiagonalFibers
public import Undec.Core.Holant.Problem.FiniteMultigraphGraphicRankBounds
public import Undec.Core.Holant.Problem.PlanarPottsDiagonalRankPolynomial

/-!
# Diagonal subset identity for the series stretch

This graph-level identity combines the selected-path rank formula with
the finite-product regrouping. The rank inequality is explicit because
the diagonal exponent is represented by natural-number subtraction.
No public-code writer or oracle reduction is used here.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Polynomial
open EdgeOccurrenceGraph

private theorem diagonalIncompletePathWeight_eq_properSum (k : ℕ) :
    diagonalIncompletePathWeight k =
      ∑ choice ∈ (Finset.univ : Finset
          (Finset (Fin (k + 1)))).erase Finset.univ,
        (X - C (1 : ℤ)) ^ (k - choice.card) := by
  classical
  have herase :
      (Finset.univ : Finset
        (Finset (Fin (k + 1)))).erase Finset.univ =
      Finset.univ.filter (fun choice => choice ≠ Finset.univ) := by
    ext choice
    simp
  rw [herase]
  unfold diagonalIncompletePathWeight
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro choice _
  by_cases hfull : choice = Finset.univ <;> simp [hfull]

/-- The exact diagonal rank-sum identity for the abstract graph series
stretch, retaining the graphic-rank inequality as an explicit input. -/
theorem edgeOccurrenceDiagonalRankPolynomial_seriesStretch_of_rankBound
    {V E : Type*} [Fintype V] [Fintype E]
    (graph : EdgeOccurrenceGraph V E) (k : ℕ)
    (hbound : ∀ selected : Finset E,
      2 * graph.graphicRank selected ≤
        graph.graphicRank Finset.univ + selected.card) :
    edgeOccurrenceDiagonalRankPolynomial (graph.seriesStretch k) =
      tutteDiagonalStretchRankSum graph.graphicRank
        (graph.graphicRank Finset.univ) (diagonalSeriesBase k) := by
  classical
  unfold edgeOccurrenceDiagonalRankPolynomial
  calc
    (∑ selected : Finset (SeriesEdge E k),
      (X - C (1 : ℤ)) ^
        ((graph.seriesStretch k).graphicRank Finset.univ +
          selected.card -
          2 * (graph.seriesStretch k).graphicRank selected)) =
      ∑ selected : Finset (SeriesEdge E k),
        (X - C (1 : ℤ)) ^
          (graph.graphicRank Finset.univ +
            (fullPaths k selected).card -
            2 * graph.graphicRank (fullPaths k selected)) *
          (X - C (1 : ℤ)) ^
            seriesIncompleteExponent k selected := by
              apply Finset.sum_congr rfl
              intro selected _
              rw [seriesStretch_diagonalExponent_of_rankBound
                graph k selected (hbound _), pow_add]
    _ = ∑ choices : E → Finset (Fin (k + 1)),
          (X - C (1 : ℤ)) ^
            (graph.graphicRank Finset.univ +
              (fullCoordinateSet choices).card -
              2 * graph.graphicRank (fullCoordinateSet choices)) *
            coordinateChoiceWeight
              (fun positions : Finset (Fin (k + 1)) =>
                (X - C (1 : ℤ)) ^ (k - positions.card)) choices := by
                  apply Fintype.sum_equiv
                    (productSubsetFiberEquiv (E := E)
                      (P := Fin (k + 1)))
                  intro selected
                  rw [show
                    (productSubsetFiberEquiv (E := E)
                      (P := Fin (k + 1))) selected =
                      productSubsetFiber selected by rfl]
                  rw [fullCoordinateSet_productSubsetFiber_eq_fullPaths,
                    coordinateChoiceWeight_productSubsetFiber]
    _ = ∑ full : Finset E,
          (X - C (1 : ℤ)) ^
            (graph.graphicRank Finset.univ + full.card -
              2 * graph.graphicRank full) *
            (∑ choice ∈ (Finset.univ : Finset
                (Finset (Fin (k + 1)))).erase Finset.univ,
              (X - C (1 : ℤ)) ^ (k - choice.card)) ^
              (Fintype.card E - full.card) := by
                exact sum_coordinateChoiceWeight_grouped
                  (E := E) (P := Fin (k + 1))
                  (w := fun positions =>
                    (X - C (1 : ℤ)) ^ (k - positions.card))
                  (f := fun full =>
                    (X - C (1 : ℤ)) ^
                      (graph.graphicRank Finset.univ + full.card -
                        2 * graph.graphicRank full))
    _ = tutteDiagonalStretchRankSum graph.graphicRank
          (graph.graphicRank Finset.univ)
          (diagonalSeriesBase k) := by
            rw [← diagonalIncompletePathWeight_eq_properSum,
              diagonalIncompletePathWeight_eq_base]
            rfl

/-- The same subset identity at the official plane-map series output.
The only unproved condition is the displayed graphic-rank inequality
for the sorted original edge-occurrence graph. -/
theorem planarPottsDiagonalRankPolynomial_seriesOutput_of_rankBound
    (input : PlanarPottsInput) (k : ℕ)
    (hbound : ∀ selected : Finset
        (Fin (planarPottsSortedEdgeRepresentatives input.val).length),
      2 * (planarPottsSortedOccurrenceGraph input).graphicRank selected ≤
        (planarPottsSortedOccurrenceGraph input).graphicRank Finset.univ +
          selected.card) :
    planarPottsDiagonalRankPolynomial
        (seriesSubdivideAllPlanarPottsInput input k) =
      tutteDiagonalStretchRankSum
        (planarPottsSortedOccurrenceGraph input).graphicRank
        ((planarPottsSortedOccurrenceGraph input).graphicRank Finset.univ)
        (diagonalSeriesBase k) := by
  exact (planarPottsDiagonalRankPolynomial_seriesOutput input k).trans
    (edgeOccurrenceDiagonalRankPolynomial_seriesStretch_of_rankBound
      (planarPottsSortedOccurrenceGraph input) k hbound)

/-- The unconditional diagonal subset identity for a finite
edge-occurrence graph, including loops and parallel edges. -/
theorem edgeOccurrenceDiagonalRankPolynomial_seriesStretch
    {V E : Type*} [Fintype V] [Fintype E]
    (graph : EdgeOccurrenceGraph V E) (k : ℕ) :
    edgeOccurrenceDiagonalRankPolynomial (graph.seriesStretch k) =
      tutteDiagonalStretchRankSum graph.graphicRank
        (graph.graphicRank Finset.univ) (diagonalSeriesBase k) := by
  classical
  exact edgeOccurrenceDiagonalRankPolynomial_seriesStretch_of_rankBound
    graph k (graph.graphicRank_diagonalBound)

/-- The official plane-map all-edge series output obeys the exact
diagonal Tutte subset identity. The public fixed-q FK theorem remains
a separate result. -/
theorem planarPottsDiagonalRankPolynomial_seriesOutput_eq_rankSum
    (input : PlanarPottsInput) (k : ℕ) :
    planarPottsDiagonalRankPolynomial
        (seriesSubdivideAllPlanarPottsInput input k) =
      tutteDiagonalStretchRankSum
        (planarPottsSortedOccurrenceGraph input).graphicRank
        ((planarPottsSortedOccurrenceGraph input).graphicRank Finset.univ)
        (diagonalSeriesBase k) := by
  exact (planarPottsDiagonalRankPolynomial_seriesOutput input k).trans
    (edgeOccurrenceDiagonalRankPolynomial_seriesStretch
      (planarPottsSortedOccurrenceGraph input) k)

end Undec.Core.Holant.Problem
