module

public import Undec.Core.Holant.Source.FiniteRelationRankedProcessedEdges
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Finset.Dedup

/-!
# A finite nondecreasing-rank edge schedule

The finite set of selected children can be processed in rank order.
Equal-rank children may occur in either order: the isolation theorem
handles ties without an extra uniqueness hypothesis.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

variable {α : Type*}

/-- A concrete finite schedule of selected children by increasing rank. -/
noncomputable def rankOrderedEdgeSchedule
    (selected : Finset α) (rank : α → ℕ) : List α :=
  selected.toList.mergeSort (fun x y => decide (rank x ≤ rank y))

theorem mem_rankOrderedEdgeSchedule_iff
    (selected : Finset α) (rank : α → ℕ) (point : α) :
    point ∈ rankOrderedEdgeSchedule selected rank ↔ point ∈ selected := by
  rw [rankOrderedEdgeSchedule,
    (List.mergeSort_perm selected.toList
      (fun x y => decide (rank x ≤ rank y))).mem_iff,
    Finset.mem_toList]

theorem rankOrderedEdgeSchedule_nodup
    (selected : Finset α) (rank : α → ℕ) :
    (rankOrderedEdgeSchedule selected rank).Nodup := by
  exact (List.nodup_mergeSort
    (le := fun x y => decide (rank x ≤ rank y))).mpr
      selected.nodup_toList

theorem rankOrderedEdgeSchedule_pairwise
    (selected : Finset α) (rank : α → ℕ) :
    (rankOrderedEdgeSchedule selected rank).Pairwise
      (fun x y => rank x ≤ rank y) := by
  unfold rankOrderedEdgeSchedule
  have htrans : ∀ x y z : α,
      decide (rank x ≤ rank y) = true →
      decide (rank y ≤ rank z) = true →
      decide (rank x ≤ rank z) = true := by
    intro x y z hxy hyz
    exact decide_eq_true ((decide_eq_true_eq.mp hxy).trans
      (decide_eq_true_eq.mp hyz))
  have htotal : ∀ x y : α,
      (decide (rank x ≤ rank y) ||
        decide (rank y ≤ rank x)) = true := by
    intro x y
    rcases le_total (rank x) (rank y) with h | h
    · simp [h]
    · simp [h]
  simpa using List.pairwise_mergeSort htrans htotal selected.toList

/-- Every previously scheduled child has no greater rank than the
current child, including when ranks tie. -/
theorem rank_le_current_of_schedule_split
    (rank : α → ℕ)
    (before after : List α) (current previous : α)
    (horder : (before ++ current :: after).Pairwise
      (fun x y => rank x ≤ rank y))
    (hprevious : previous ∈ before) :
    rank previous ≤ rank current :=
  (List.pairwise_append.mp horder).2.2
    previous hprevious current (by simp)

/-- A duplicate-free schedule has not processed its current child. -/
theorem current_not_mem_before_of_schedule_nodup
    (before after : List α) (current : α)
    (hnodup : (before ++ current :: after).Nodup) :
    current ∉ before := by
  have hdisjoint := (List.nodup_append.mp hnodup).2.2
  intro hmem
  exact (hdisjoint current hmem current List.mem_cons_self) rfl

/-- The concrete sorted schedule supplies exactly the two hypotheses
needed by the next-edge non-loop theorem at every prefix split. -/
theorem rankOrderedEdgeSchedule_prefix
    [DecidableEq α]
    (selected : Finset α) (rank : α → ℕ)
    (before after : List α) (current : α)
    (hsplit : rankOrderedEdgeSchedule selected rank =
      before ++ current :: after) :
    current ∉ before.toFinset ∧
      ∀ previous ∈ before.toFinset, rank previous ≤ rank current := by
  have hnodup := rankOrderedEdgeSchedule_nodup selected rank
  have horder := rankOrderedEdgeSchedule_pairwise selected rank
  rw [hsplit] at hnodup horder
  constructor
  · simpa using current_not_mem_before_of_schedule_nodup
      before after current hnodup
  · intro previous hprevious
    exact rank_le_current_of_schedule_split rank before after
      current previous horder (by simpa using hprevious)

/-- Each edge in the concrete sorted schedule joins two distinct
processed-parent components at the moment it is selected. -/
theorem rankOrderedEdgeSchedule_next_not_connected
    [DecidableEq α]
    (selected : Finset α) (rank : α → ℕ) (parent : α → α)
    (hdescent : ∀ point ∈ selected,
      rank (parent point) < rank point)
    (before after : List α) (current : α)
    (hsplit : rankOrderedEdgeSchedule selected rank =
      before ++ current :: after) :
    ¬ Relation.EqvGen
        (ProcessedParentStep before.toFinset parent)
        current (parent current) := by
  obtain ⟨hnew, hordered⟩ := rankOrderedEdgeSchedule_prefix
    selected rank before after current hsplit
  have hbefore : ∀ point ∈ before.toFinset, point ∈ selected := by
    intro point hmem
    apply (mem_rankOrderedEdgeSchedule_iff selected rank point).mp
    rw [hsplit]
    exact List.mem_append.mpr (Or.inl (by simpa using hmem))
  have hcurrent : current ∈ selected := by
    apply (mem_rankOrderedEdgeSchedule_iff selected rank current).mp
    rw [hsplit]
    exact List.mem_append.mpr
      (Or.inr List.mem_cons_self)
  exact processedParentStep_child_not_connected_parent
    before.toFinset rank parent
    (fun point hmem => hdescent point (hbefore point hmem))
    current hnew hordered (hdescent current hcurrent)

end Undec.Core.Holant.Source
