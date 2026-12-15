module

public import Undec.Core.Holant.Problem.FiniteMultigraphIndexedGapCount
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max

/-!
# Canonical labels for detached path runs

A detached run lies between two consecutive missing path edges. It
can be labeled by the right missing edge: every missing edge except
the first is such a label. This file proves that cardinality and the
existence of an internal vertex representative for each label.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.EdgeOccurrenceGraph

/-- Missing positions with another missing position strictly before
them. Each is the right edge of exactly one detached run. -/
noncomputable def nonFirstMissing {α : Type*} [LinearOrder α]
    (missing : Finset α) : Finset α := by
  classical
  exact missing.filter fun right => ∃ left ∈ missing, left < right

theorem mem_nonFirstMissing_iff {α : Type*} [LinearOrder α]
    (missing : Finset α) (right : α) :
    right ∈ nonFirstMissing missing ↔
      right ∈ missing ∧ ∃ left ∈ missing, left < right := by
  classical
  simp [nonFirstMissing]

/-- Every label is a missing position other than the least one. -/
theorem nonFirstMissing_eq_erase_min {α : Type*} [LinearOrder α]
    (missing : Finset α) (hMissing : missing.Nonempty) :
    nonFirstMissing missing = missing.erase (missing.min' hMissing) := by
  classical
  ext right
  rw [mem_nonFirstMissing_iff, Finset.mem_erase]
  constructor
  · rintro ⟨hRight, ⟨left, hLeft, hLt⟩⟩
    refine ⟨?_, hRight⟩
    intro hEq
    subst right
    exact (not_lt_of_ge (missing.min'_le left hLeft)) hLt
  · rintro ⟨hNe, hRight⟩
    refine ⟨hRight, missing.min' hMissing,
      missing.min'_mem hMissing, ?_⟩
    exact lt_of_le_of_ne (missing.min'_le right hRight) (Ne.symm hNe)

/-- A nonempty finite missing set has one fewer detached-run labels
than missing positions; the empty case uses natural subtraction. -/
theorem nonFirstMissing_card {α : Type*} [LinearOrder α]
    (missing : Finset α) :
    (nonFirstMissing missing).card = missing.card - 1 := by
  classical
  by_cases hMissing : missing.Nonempty
  · rw [nonFirstMissing_eq_erase_min missing hMissing,
      Finset.card_erase_of_mem (missing.min'_mem hMissing)]
  · have hEmpty : missing = ∅ := by
      exact Finset.not_nonempty_iff_eq_empty.mp hMissing
    simp [hEmpty, nonFirstMissing]

/-- A right-gap label `right` is at path position at least one and
at most `k`, so it names an internal vertex. -/
def gapMiddleIndex {k : ℕ}
    (selected : Finset (Fin (k + 1)))
    (right : ↥(nonFirstMissing (missingPathEdges selected))) : Fin k := by
  have hPos : 0 < right.val.val := by
    obtain ⟨left, _, hLt⟩ :=
      ((mem_nonFirstMissing_iff _ right.val).mp right.property).2
    omega
  exact ⟨right.val.val - 1, by omega⟩

section EdgeOccurrences

variable {E : Type*} [Fintype E]

/-- Detached-run labels for every original edge occurrence, keeping
the occurrence and right missing position together. -/
noncomputable def detachedGapLabels {k : ℕ}
    (selected : Finset (SeriesEdge E k)) :
    Finset (E × Fin (k + 1)) := by
  classical
  exact Finset.univ.filter fun pair =>
    pair.2 ∈ nonFirstMissing
      (missingPathEdges (selectedPathEdges selected pair.1))

theorem mem_detachedGapLabels_iff {k : ℕ}
    (selected : Finset (SeriesEdge E k))
    (edge : E) (right : Fin (k + 1)) :
    (edge, right) ∈ detachedGapLabels selected ↔
      right ∈ nonFirstMissing
        (missingPathEdges (selectedPathEdges selected edge)) := by
  simp [detachedGapLabels]

private theorem card_eq_sum_indicator {X : Type*}
    [Fintype X] [DecidableEq X] (elements : Finset X) :
    elements.card =
      ∑ element : X, if element ∈ elements then (1 : ℕ) else 0 := by
  simp

/-- The global label count is the sum of one-path gap counts. -/
theorem detachedGapLabels_card {k : ℕ}
    (selected : Finset (SeriesEdge E k)) :
    (detachedGapLabels selected).card =
      ∑ edge : E, pathGapCount (selectedPathEdges selected edge) := by
  classical
  rw [card_eq_sum_indicator, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro edge _
  rw [pathGapCount, ← nonFirstMissing_card, card_eq_sum_indicator]
  apply Finset.sum_congr rfl
  intro right _
  simp only [mem_detachedGapLabels_iff]

private theorem selected_card_eq_sum_path_cards {k : ℕ}
    (selected : Finset (SeriesEdge E k)) :
    selected.card =
      ∑ edge : E, (selectedPathEdges selected edge).card := by
  classical
  rw [card_eq_sum_indicator, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro edge _
  rw [card_eq_sum_indicator]
  apply Finset.sum_congr rfl
  intro index _
  simp only [mem_selectedPathEdges_iff]

private theorem fullPaths_card_eq_sum_complete {k : ℕ}
    (selected : Finset (SeriesEdge E k)) :
    (fullPaths k selected).card =
      ∑ edge : E,
        if missingPathEdges (selectedPathEdges selected edge) = ∅
        then (1 : ℕ) else 0 := by
  classical
  rw [card_eq_sum_indicator]
  apply Finset.sum_congr rfl
  intro edge _
  simp only [missing_selectedPathEdges_eq_empty_iff_fullPaths]

/-- The indexed-gap count is the additive combinatorial identity
needed to turn the general quotient equivalence into the series-rank
equation. This theorem requires no graph endpoints or planarity. -/
theorem detachedGapLabels_card_add_selected_card {k : ℕ}
    (selected : Finset (SeriesEdge E k)) :
    (detachedGapLabels selected).card + selected.card =
      k * Fintype.card E + (fullPaths k selected).card := by
  classical
  rw [detachedGapLabels_card,
    selected_card_eq_sum_path_cards,
    fullPaths_card_eq_sum_complete]
  rw [← Finset.sum_add_distrib]
  calc
    (∑ edge : E,
      (pathGapCount (selectedPathEdges selected edge) +
        (selectedPathEdges selected edge).card)) =
      ∑ edge : E,
        (k + (if missingPathEdges
          (selectedPathEdges selected edge) = ∅ then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro edge _
        exact pathGapCount_add_selected_card k
          (selectedPathEdges selected edge)
    _ = k * Fintype.card E +
        ∑ edge : E,
          if missingPathEdges
            (selectedPathEdges selected edge) = ∅ then 1 else 0 := by
        rw [Finset.sum_add_distrib]
        simp [Nat.mul_comm]

end EdgeOccurrences

end Undec.Core.Holant.Problem.EdgeOccurrenceGraph
