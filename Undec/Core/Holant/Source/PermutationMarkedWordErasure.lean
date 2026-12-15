module

public import Undec.Core.Holant.Source.PermutationCycleWordSplice
public import Undec.Core.Holant.Source.PermutationMarkedSegmentSwap

/-!
# Consumed targets in a marked face cycle

The first-return permutation on marked targets is represented by
`List.formPerm` when their cyclic order is known. Erasing a used
target from that permutation agrees with deleting it from the word.
The repeated-gap update below combines the exact face-output swap,
two erasures, and rotation to the next active target.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

open Equiv Equiv.Perm

variable {α : Type*} [DecidableEq α]

theorem eraseReturnPoint_formPerm_head
    (head : α) (tail : List α)
    (hnodup : (head :: tail).Nodup) :
    eraseReturnPoint (List.formPerm (head :: tail)) head =
      List.formPerm tail := by
  cases tail with
  | nil => simp [eraseReturnPoint]; rfl
  | cons next rest =>
      have hnext : List.formPerm (head :: next :: rest) head = next :=
        List.formPerm_apply_head head next rest hnodup
      rw [eraseReturnPoint, hnext, List.formPerm_cons_cons]
      simp

theorem eraseReturnPoint_formPerm_last
    (head last : α) (middle : List α)
    (hnodup : (head :: middle ++ [last]).Nodup) :
    eraseReturnPoint (List.formPerm (head :: middle ++ [last]))
      last = List.formPerm (head :: middle) := by
  have hlast : List.formPerm (head :: middle ++ [last]) last =
      head := by
    simpa only [List.cons_append] using
      List.formPerm_cons_concat_apply_last head last middle
  rw [eraseReturnPoint, hlast,
    formPerm_append_fresh_last head last middle hnodup]
  rw [swap_comm last head]
  simp

/-- A used target that has become a singleton return cycle erases
without changing the return permutation. -/
theorem eraseReturnPoint_of_fixed
    (next : Equiv.Perm α) (point : α) (hfixed : next point = point) :
    eraseReturnPoint next point = next := by
  simp [eraseReturnPoint, hfixed]; rfl

/-- Exact abstract update for a repeated gap: the old cyclic word
ends in the west target and starts at the east target; after the
face-output swap and two erasures, the new cyclic word is the
unconsumed `nextBlock ++ middle` block. -/
theorem repeatedGap_swap_erase_word
    (east west : α) (middle nextBlock : List α)
    (hnodup : (east :: middle ++ nextBlock ++ [west]).Nodup) :
    let old := List.formPerm
      (east :: middle ++ nextBlock ++ [west])
    eraseReturnPoint
        (eraseReturnPoint (swap east west * old) west) east =
      List.formPerm (nextBlock ++ middle) := by
  have hshort : (east :: middle ++ nextBlock).Nodup := by
    have h := hnodup
    simpa only [List.cons_append, List.append_assoc] using
      (List.nodup_append.mp h).1
  have hwest : west ∉ east :: middle ++ nextBlock := by
    have hfull : ((east :: middle ++ nextBlock) ++ [west]).Nodup := by
      simpa only [List.cons_append, List.append_assoc] using hnodup
    intro hmem
    exact (List.disjoint_of_nodup_append hfull) hmem (by simp)
  have hsplit :
      swap east west *
          List.formPerm (east :: middle ++ nextBlock ++ [west]) =
        List.formPerm (east :: middle ++ nextBlock) := by
    simpa [List.append_assoc] using
      swap_formPerm_drop_last east west (middle ++ nextBlock) hnodup
  have hfixed :
      List.formPerm (east :: middle ++ nextBlock) west = west :=
    List.formPerm_apply_of_notMem hwest
  dsimp only
  rw [hsplit, eraseReturnPoint_of_fixed _ _ hfixed]
  calc
    eraseReturnPoint (List.formPerm (east :: middle ++ nextBlock))
        east = List.formPerm (middle ++ nextBlock) := by
      simpa only [List.cons_append] using
        eraseReturnPoint_formPerm_head east
          (middle ++ nextBlock) hshort
    _ = List.formPerm (nextBlock ++ middle) :=
      List.formPerm_eq_of_isRotated
        (List.nodup_cons.mp hshort).2
        List.isRotated_append

/-- Exact abstract update when a face-output swap merges two marked
cycles at their heads, then both used targets are forgotten. -/
theorem merge_swap_erase_heads
    (first second : α) (left right : List α)
    (hnodup : (first :: left ++ (second :: right)).Nodup) :
    let old := List.formPerm (first :: left) *
      List.formPerm (second :: right)
    eraseReturnPoint
        (eraseReturnPoint (swap first second * old) first) second =
      List.formPerm (right ++ left) := by
  have hshort : (left ++ (second :: right)).Nodup := by
    exact (List.nodup_cons.mp hnodup).2
  have hrot : (left ++ (second :: right)) ~r
      ((second :: right) ++ left) := List.isRotated_append
  have hrotNodup : ((second :: right) ++ left).Nodup := by
    exact (List.nodup_append_comm).mp hshort
  have hmerge := swap_formPerm_merge_at_heads
    first second left right hnodup
  dsimp only
  rw [hmerge]
  have hhead :
      eraseReturnPoint
          (List.formPerm (first :: left ++ (second :: right)))
          first =
        List.formPerm (left ++ (second :: right)) := by
    simpa only [List.cons_append] using
      eraseReturnPoint_formPerm_head first
        (left ++ (second :: right)) hnodup
  rw [hhead, List.formPerm_eq_of_isRotated hshort hrot]
  simpa only [List.cons_append] using
    eraseReturnPoint_formPerm_head second (right ++ left)
      hrotNodup

end Undec.Core.Holant.Source.Permutation
