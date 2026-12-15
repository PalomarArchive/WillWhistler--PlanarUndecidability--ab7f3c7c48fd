module

public import Undec.Core.Holant.Problem.FiniteMultigraphSeriesFiberArithmetic

/-!
# Diagonal rank exponent under a series stretch

The selected-path rank law and the per-edge gap identity determine the
diagonal Tutte exponent. A graphic-rank inequality is stated explicitly
because subtraction in `ℕ` truncates. Its graph-theoretic proof is kept
separate from this arithmetic calculation.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.EdgeOccurrenceGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem seriesStretch_diagonalExponent_of_rankBound
    (graph : EdgeOccurrenceGraph V E) (k : ℕ)
    (selected : Finset (SeriesEdge E k))
    (hbound :
      2 * graph.graphicRank (fullPaths k selected) ≤
        graph.graphicRank Finset.univ +
          (fullPaths k selected).card) :
    (graph.seriesStretch k).graphicRank Finset.univ + selected.card -
        2 * (graph.seriesStretch k).graphicRank selected =
      (graph.graphicRank Finset.univ +
          (fullPaths k selected).card -
        2 * graph.graphicRank (fullPaths k selected)) +
          seriesIncompleteExponent k selected := by
  classical
  rw [seriesStretch_fullGraphicRank,
    seriesStretch_graphicRank]
  have hgap := seriesIncompleteExponent_add_selected_card k selected
  have hcard := fullPaths_card_le k selected
  omega

end Undec.Core.Holant.Problem.EdgeOccurrenceGraph
