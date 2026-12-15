module

public import Undec.Core.Holant.Problem.FiniteMultigraphSeriesRank

/-!
# Counting detached runs in a selected finite path

The missing edge positions divide a path into source-attached,
target-attached and detached runs. The detached runs are indexed by
consecutive missing positions, so their expected count is the number
of missing positions minus one. This file proves the numeric identity
needed after a quotient theorem identifies those runs. It does not
yet construct the consecutive-gap quotient or its bijection.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.EdgeOccurrenceGraph

/-- Missing edge positions in a path with `k` internal vertices. -/
def missingPathEdges {k : ℕ} (selected : Finset (Fin (k + 1))) :
    Finset (Fin (k + 1)) := Finset.univ \ selected

/-- Numeric count assigned to the detached internal runs of the
path. A complete path has no missing positions and count zero. -/
def pathGapCount {k : ℕ} (selected : Finset (Fin (k + 1))) : ℕ :=
  (missingPathEdges selected).card - 1

theorem missingPathEdges_eq_empty_iff {k : ℕ}
    (selected : Finset (Fin (k + 1))) :
    missingPathEdges selected = ∅ ↔ selected = Finset.univ := by
  simp [missingPathEdges, Finset.sdiff_eq_empty_iff_subset]

theorem missingPathEdges_card_add_selected_card (k : ℕ)
    (selected : Finset (Fin (k + 1))) :
    (missingPathEdges selected).card + selected.card = k + 1 := by
  simpa [missingPathEdges] using
    (Finset.card_sdiff_add_card_eq_card
      (Finset.subset_univ selected))

/-- A path with `k` internal vertices contributes one extra to the
edge/gap count exactly when all `k+1` path edges are selected. -/
theorem pathGapCount_add_selected_card (k : ℕ)
    (selected : Finset (Fin (k + 1))) :
    pathGapCount selected + selected.card =
      k + (if missingPathEdges selected = ∅ then 1 else 0) := by
  have hCard := missingPathEdges_card_add_selected_card k selected
  by_cases hEmpty : missingPathEdges selected = ∅
  · simpa [pathGapCount, hEmpty] using hCard
  · have hNonzero : (missingPathEdges selected).card ≠ 0 := by
      intro hZero
      exact hEmpty (Finset.card_eq_zero.mp hZero)
    simp only [ite_eq_right hEmpty, add_zero]
    change (missingPathEdges selected).card - 1 + selected.card = k
    omega

section EdgeOccurrences

variable {E : Type*} [Fintype E]

/-- The selected positions along one original edge occurrence. -/
noncomputable def selectedPathEdges {k : ℕ}
    (selected : Finset (SeriesEdge E k)) (edge : E) :
    Finset (Fin (k + 1)) := by
  classical
  exact Finset.univ.filter fun index => (edge, index) ∈ selected

omit [Fintype E] in
theorem mem_selectedPathEdges_iff {k : ℕ}
    (selected : Finset (SeriesEdge E k)) (edge : E)
    (index : Fin (k + 1)) :
    index ∈ selectedPathEdges selected edge ↔
      (edge, index) ∈ selected := by
  simp [selectedPathEdges]

/-- The path has no missing edge position exactly when its original
edge occurs in the full-path set used by the series-rank theorem. -/
theorem missing_selectedPathEdges_eq_empty_iff_fullPaths
    {k : ℕ} (selected : Finset (SeriesEdge E k)) (edge : E) :
    missingPathEdges (selectedPathEdges selected edge) = ∅ ↔
      edge ∈ fullPaths k selected := by
  rw [missingPathEdges_eq_empty_iff, mem_fullPaths_iff]
  constructor
  · intro h index
    have hMember : index ∈ selectedPathEdges selected edge := by
      rw [h]
      exact Finset.mem_univ index
    exact (mem_selectedPathEdges_iff selected edge index).mp hMember
  · intro h
    apply Finset.eq_univ_iff_forall.mpr
    intro index
    exact (mem_selectedPathEdges_iff selected edge index).mpr (h index)

end EdgeOccurrences

end Undec.Core.Holant.Problem.EdgeOccurrenceGraph
