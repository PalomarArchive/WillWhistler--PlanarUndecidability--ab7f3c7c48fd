module

public import Undec.Core.Holant.Problem.FiniteMultigraphGeneralStretchQuotient

/-!
# Full graphic rank under a uniform series stretch

The general selected-subset rank law specializes to the full edge set:
each inserted internal vertex increases full rank by one. This is the
rank parameter used by the diagonal Tutte digit identity. The theorem
does not use planarity or exclude loops, bridges, or parallel edges.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.EdgeOccurrenceGraph

variable {V E : Type*} [Fintype V] [Fintype E]

theorem fullPaths_univ (k : ℕ) :
    fullPaths (E := E) k
        (Finset.univ : Finset (SeriesEdge E k)) = Finset.univ := by
  classical
  ext edge
  simp [mem_fullPaths_iff]

theorem seriesStretch_fullGraphicRank
    (graph : EdgeOccurrenceGraph V E) (k : ℕ) :
    (graph.seriesStretch k).graphicRank Finset.univ =
      graph.graphicRank Finset.univ + k * Fintype.card E := by
  classical
  have h := seriesStretch_graphicRank graph k
    (Finset.univ : Finset (SeriesEdge E k))
  rw [fullPaths_univ] at h
  have hcard :
      Fintype.card (SeriesEdge E k) =
        Fintype.card E * (k + 1) := by
    simp [SeriesEdge, Fintype.card_prod]
  rw [Finset.card_univ, hcard, Finset.card_univ] at h
  have hmul : Fintype.card E * (k + 1) =
      Fintype.card E * k + Fintype.card E := by
    exact Nat.mul_succ _ _
  rw [hmul] at h
  have hcomm : Fintype.card E * k = k * Fintype.card E :=
    Nat.mul_comm _ _
  omega

end Undec.Core.Holant.Problem.EdgeOccurrenceGraph
