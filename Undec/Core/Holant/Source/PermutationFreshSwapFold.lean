module

public import Mathlib.GroupTheory.Perm.List

/-!
# Pointwise action of fresh output-swap packets

For a packet whose transposition endpoints are pairwise distinct, a
value not named by the packet stays fixed; a value named as one
endpoint is sent to its mate by exactly that entry. These facts turn
a south-join permutation fold into a local successor table.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

open Equiv Equiv.Perm

variable {α : Type*} [DecidableEq α]

def FreshPair (earlier later : α × α) : Prop :=
  later.1 ≠ earlier.1 ∧ later.1 ≠ earlier.2 ∧
    later.2 ≠ earlier.1 ∧ later.2 ≠ earlier.2

def swapFoldFrom
    (start : Equiv.Perm α) (packet : List (α × α)) :
    Equiv.Perm α :=
  packet.foldl (fun current entry =>
    swap entry.1 entry.2 * current) start

/-- Output-swap folds commute with a fixed right factor. -/
theorem swapFoldFrom_mul_right
    (first second : Equiv.Perm α) (packet : List (α × α)) :
    swapFoldFrom (first * second) packet =
      swapFoldFrom first packet * second := by
  induction packet generalizing first with
  | nil => rfl
  | cons pair rest ih =>
      change swapFoldFrom
          (Equiv.swap pair.1 pair.2 * (first * second)) rest =
        swapFoldFrom
          (Equiv.swap pair.1 pair.2 * first) rest * second
      rw [← mul_assoc]
      exact ih (Equiv.swap pair.1 pair.2 * first)

theorem swapFoldFrom_apply_of_avoids
    (start : Equiv.Perm α) (packet : List (α × α))
    (point value : α)
    (hstart : start point = value)
    (havoid : ∀ entry ∈ packet,
      value ≠ entry.1 ∧ value ≠ entry.2) :
    swapFoldFrom start packet point = value := by
  induction packet generalizing start with
  | nil => exact hstart
  | cons entry rest ih =>
      have hhead := havoid entry (by simp)
      have htail : ∀ item ∈ rest,
          value ≠ item.1 ∧ value ≠ item.2 := by
        intro item hitem
        exact havoid item (by simp [hitem])
      change swapFoldFrom
        (swap entry.1 entry.2 * start) rest point = value
      apply ih _
      · rw [mul_apply, hstart]
        exact Equiv.swap_apply_of_ne_of_ne hhead.1 hhead.2
      · exact htail

theorem swapFoldFrom_apply_of_selected
    (start : Equiv.Perm α) (packet : List (α × α))
    (hpacket : packet.Pairwise FreshPair)
    (entry : α × α) (hentry : entry ∈ packet)
    (point : α) (hstart : start point = entry.1) :
    swapFoldFrom start packet point = entry.2 := by
  induction packet generalizing start with
  | nil => simp at hentry
  | cons head rest ih =>
      have hheadFresh := (List.pairwise_cons.mp hpacket).1
      have hrestFresh := (List.pairwise_cons.mp hpacket).2
      rcases List.mem_cons.mp hentry with heq | htail
      · subst entry
        have hmateAvoid : ∀ item ∈ rest,
            head.2 ≠ item.1 ∧ head.2 ≠ item.2 := by
          intro item hitem
          have hfresh := hheadFresh item hitem
          exact ⟨hfresh.2.1.symm, hfresh.2.2.2.symm⟩
        change swapFoldFrom
          (swap head.1 head.2 * start) rest point = head.2
        apply swapFoldFrom_apply_of_avoids _ _ _ _ ?_ hmateAvoid
        rw [mul_apply, hstart]
        exact Equiv.swap_apply_left _ _
      · have hfresh := hheadFresh entry htail
        have hnew : (swap head.1 head.2 * start) point =
            entry.1 := by
          rw [mul_apply, hstart]
          exact Equiv.swap_apply_of_ne_of_ne
            hfresh.1 hfresh.2.1
        change swapFoldFrom
          (swap head.1 head.2 * start) rest point = entry.2
        exact ih _ hrestFresh htail hnew

theorem swapFoldFrom_apply_of_selected_second
    (start : Equiv.Perm α) (packet : List (α × α))
    (hpacket : packet.Pairwise FreshPair)
    (entry : α × α) (hentry : entry ∈ packet)
    (point : α) (hstart : start point = entry.2) :
    swapFoldFrom start packet point = entry.1 := by
  induction packet generalizing start with
  | nil => simp at hentry
  | cons head rest ih =>
      have hheadFresh := (List.pairwise_cons.mp hpacket).1
      have hrestFresh := (List.pairwise_cons.mp hpacket).2
      rcases List.mem_cons.mp hentry with heq | htail
      · subst entry
        have hmateAvoid : ∀ item ∈ rest,
            head.1 ≠ item.1 ∧ head.1 ≠ item.2 := by
          intro item hitem
          have hfresh := hheadFresh item hitem
          exact ⟨hfresh.1.symm, hfresh.2.2.1.symm⟩
        change swapFoldFrom
          (swap head.1 head.2 * start) rest point = head.1
        apply swapFoldFrom_apply_of_avoids _ _ _ _ ?_ hmateAvoid
        rw [mul_apply, hstart]
        exact Equiv.swap_apply_right _ _
      · have hfresh := hheadFresh entry htail
        have hnew : (swap head.1 head.2 * start) point =
            entry.2 := by
          rw [mul_apply, hstart]
          exact Equiv.swap_apply_of_ne_of_ne
            hfresh.2.2.1 hfresh.2.2.2
        change swapFoldFrom
          (swap head.1 head.2 * start) rest point = entry.1
        exact ih _ hrestFresh htail hnew

end Undec.Core.Holant.Source.Permutation
