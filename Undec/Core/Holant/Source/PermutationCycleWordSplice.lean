module

public import Mathlib.GroupTheory.Perm.List

/-!
# Exact target-cycle splicing under a face-output swap

`List.formPerm` represents the cyclic successor on a list of distinct
marked boundary targets. Swapping two successor outputs at the first
and last target of a word removes the latter from the long cycle.
The result is algebraic; an application to a map must separately show
that its first-return successor on marked targets is this permutation.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

open Equiv Equiv.Perm

variable {α : Type*} [DecidableEq α]

private theorem swap_braid
    (a x b : α) (hab : a ≠ b) (hxb : x ≠ b) :
    swap a x * swap x b = swap a b * swap a x := by
  have hconjugate := swap_mul_swap_mul_swap
    (x := b) (y := x) (z := a) hxb.symm hab.symm
  rw [swap_comm x a, swap_comm b x] at hconjugate
  calc
    swap a x * swap x b =
        (swap a x * swap x b * swap a x) * swap a x := by
          simp [mul_assoc]
    _ = swap a b * swap a x := by rw [hconjugate]

/-- Inserting a fresh target at the end of a nonempty cyclic word is
left multiplication by a swap with the old first target. -/
theorem formPerm_append_fresh_last
    (a b : α) (rest : List α)
    (hnodup : (a :: rest ++ [b]).Nodup) :
    List.formPerm (a :: rest ++ [b]) =
      swap a b * List.formPerm (a :: rest) := by
  induction rest generalizing a with
  | nil => simp
  | cons x xs ih =>
      have hab : a ≠ b := by
        intro heq
        exact (List.nodup_cons.mp hnodup).1 (by simp [heq])
      have hxb : x ≠ b := by
        intro heq
        exact (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1
          (by simp [heq])
      have htail : (x :: xs ++ [b]).Nodup :=
        (List.nodup_cons.mp hnodup).2
      calc
        List.formPerm (a :: x :: xs ++ [b]) =
            swap a x * List.formPerm (x :: xs ++ [b]) := by
              simpa only [List.cons_append] using
                List.formPerm_cons_cons a x (xs ++ [b])
        _ = swap a x * (swap x b * List.formPerm (x :: xs)) := by
              rw [ih x htail]
        _ = swap a b * List.formPerm (a :: x :: xs) := by
              rw [List.formPerm_cons_cons, ← mul_assoc,
                swap_braid a x b hab hxb]
              simp only [mul_assoc]

/-- A same-face join at the first and last marked target splits off
the latter as a singleton; all other marked targets remain in the
cycle represented by the shortened word. -/
theorem swap_formPerm_drop_last
    (a b : α) (rest : List α)
    (hnodup : (a :: rest ++ [b]).Nodup) :
    swap a b * List.formPerm (a :: rest ++ [b]) =
      List.formPerm (a :: rest) := by
  rw [formPerm_append_fresh_last a b rest hnodup]
  simp

/-- Swapping incoming targets on two disjoint marked cycles merges
them in the order obtained by concatenating words that start at those
targets. The nodup hypothesis includes disjointness of the words. -/
theorem formPerm_merge_at_heads
    (a b : α) (left right : List α)
    (hnodup : (a :: left ++ (b :: right)).Nodup) :
    List.formPerm (a :: left ++ (b :: right)) =
      swap a b *
        (List.formPerm (a :: left) *
          List.formPerm (b :: right)) := by
  induction left generalizing a with
  | nil =>
      simp [List.formPerm_cons_cons]
  | cons x xs ih =>
      have hab : a ≠ b := by
        intro heq
        exact (List.nodup_cons.mp hnodup).1 (by simp [heq])
      have hxb : x ≠ b := by
        intro heq
        exact (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1
          (by simp [heq])
      have htail : (x :: xs ++ (b :: right)).Nodup :=
        (List.nodup_cons.mp hnodup).2
      calc
        List.formPerm (a :: x :: xs ++ (b :: right)) =
            swap a x * List.formPerm (x :: xs ++ (b :: right)) := by
              simpa only [List.cons_append] using
                List.formPerm_cons_cons a x (xs ++ (b :: right))
        _ = swap a x *
              (swap x b *
                (List.formPerm (x :: xs) *
                  List.formPerm (b :: right))) := by
              rw [ih x htail]
        _ = swap a b *
              (List.formPerm (a :: x :: xs) *
                List.formPerm (b :: right)) := by
              rw [List.formPerm_cons_cons, ← mul_assoc,
                swap_braid a x b hab hxb]
              simp only [mul_assoc]

/-- The inverse direction is the direct face-join update. -/
theorem swap_formPerm_merge_at_heads
    (a b : α) (left right : List α)
    (hnodup : (a :: left ++ (b :: right)).Nodup) :
    swap a b *
        (List.formPerm (a :: left) *
          List.formPerm (b :: right)) =
      List.formPerm (a :: left ++ (b :: right)) :=
  (formPerm_merge_at_heads a b left right hnodup).symm

end Undec.Core.Holant.Source.Permutation
