module

public import Undec.Core.Holant.Source.PermutationMarkedWordErasure

/-!
# Drop a suffix from an exact marked return word

Erasing the last marked point of a nodup cyclic word restricts its
first-return presentation to the prefix. Repeating this drops any
suffix while keeping the literal ambient permutation unchanged.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

open Equiv Equiv.Perm

variable {α : Type*} [DecidableEq α]

theorem FirstReturnOnMarked.dropLast_formPerm
    (permutation : Equiv.Perm α)
    (head last : α) (middle : List α)
    (hnodup : (head :: middle ++ [last]).Nodup)
    (hreturn : FirstReturnOnMarked permutation
      {point | point ∈ head :: middle ++ [last]}
      (List.formPerm (head :: middle ++ [last]))) :
    FirstReturnOnMarked permutation
      {point | point ∈ head :: middle}
      (List.formPerm (head :: middle)) := by
  let front := head :: middle
  have hfull : (front ++ [last]).Nodup := by
    simpa [front, List.cons_append, List.append_assoc] using hnodup
  have hlastNot : last ∉ front := by
    intro hmem
    exact (List.disjoint_of_nodup_append hfull) hmem (by simp)
  have hset : ({point | point ∈ head :: middle ++ [last]} \ {last}) =
      {point | point ∈ head :: middle} := by
    change ({point | point ∈ front ++ [last]} \ {last}) =
      {point | point ∈ front}
    ext point
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq,
      Set.mem_singleton_iff, List.mem_append, List.mem_singleton]
    by_cases hpoint : point = last
    · subst point
      simp [hlastNot]
    · simp [hpoint]
  have hlast : last ∈ (head :: middle ++ [last]) := by simp
  have herase := hreturn.erase permutation
    {point | point ∈ head :: middle ++ [last]}
    (List.formPerm (head :: middle ++ [last]))
    last hlast
  rw [hset, eraseReturnPoint_formPerm_last head last middle hnodup] at herase
  exact herase

theorem FirstReturnOnMarked.dropSuffix_formPerm
    (permutation : Equiv.Perm α)
    (head : α) (middle suffix : List α)
    (hnodup : ((head :: middle) ++ suffix).Nodup)
    (hreturn : FirstReturnOnMarked permutation
      {point | point ∈ (head :: middle) ++ suffix}
      (List.formPerm ((head :: middle) ++ suffix))) :
    FirstReturnOnMarked permutation
      {point | point ∈ head :: middle}
      (List.formPerm (head :: middle)) := by
  revert hnodup hreturn
  induction suffix using List.reverseRecOn with
  | nil =>
      intro hnodup hreturn
      simpa using hreturn
  | append_singleton suffix last ih =>
      intro hnodup hreturn
      have hfull : (head :: (middle ++ suffix) ++ [last]).Nodup := by
        simpa [List.append_assoc] using hnodup
      have hdrop := FirstReturnOnMarked.dropLast_formPerm
        permutation head last (middle ++ suffix) hfull (by
          simpa [List.append_assoc] using hreturn)
      have hprev : ((head :: middle) ++ suffix).Nodup := by
        have hfull2 : (((head :: middle) ++ suffix) ++ [last]).Nodup := by
          simpa [List.append_assoc] using hnodup
        exact List.Nodup.of_append_left hfull2
      exact ih hprev (by simpa [List.append_assoc] using hdrop)

theorem FirstReturnOnMarked.dropHead_formPerm
    (permutation : Equiv.Perm α)
    (head : α) (tail : List α)
    (hnodup : (head :: tail).Nodup)
    (hreturn : FirstReturnOnMarked permutation
      {point | point ∈ head :: tail}
      (List.formPerm (head :: tail))) :
    FirstReturnOnMarked permutation
      {point | point ∈ tail}
      (List.formPerm tail) := by
  have hheadNot : head ∉ tail := (List.nodup_cons.mp hnodup).1
  have hset : ({point | point ∈ head :: tail} \ {head}) =
      {point | point ∈ tail} := by
    ext point
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq,
      Set.mem_singleton_iff, List.mem_cons]
    by_cases hpoint : point = head
    · subst point
      simp [hheadNot]
    · simp [hpoint]
  have herase := hreturn.erase permutation
    {point | point ∈ head :: tail}
    (List.formPerm (head :: tail))
    head (by simp)
  rw [hset, eraseReturnPoint_formPerm_head head tail hnodup] at herase
  exact herase

end Undec.Core.Holant.Source.Permutation
