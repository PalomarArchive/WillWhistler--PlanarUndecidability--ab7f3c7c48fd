module

public import Undec.SingleConstraint.RankOneClosure
public import Undec.SingleConstraint.RankOneJoin
import Mathlib.Data.List.Rotate

/-! Planar moves on both periods of a doubled rank-one word. -/

@[expose] public section

namespace Undec.SingleConstraint.RankOneClosure

open Signature
open scoped BigOperators

variable {q n m k : ℕ}

/-- The rank-one tensor with factors read in the order of the list. -/
noncomputable abbrev rankOneListTensor (l : List (Fin q → Qbar)) : Signature Qbar q := rankOneTensor l.get

private theorem tensor_eq_ofFn {f : Fin n → Fin q → Qbar} {g : Fin m → Fin q → Qbar}
    (words : List.ofFn f = List.ofFn g) : rankOneTensor f = rankOneTensor g := by
  have len : n = m := by simpa using congrArg List.length words
  subst m
  rw [List.ofFn_injective words]

/-- Listing the factors of a finite tuple gives its same ordered tensor. -/
theorem rankOneListTensor_ofFn (f : Fin n → Fin q → Qbar) :
    rankOneListTensor (List.ofFn f) = rankOneTensor f :=
  tensor_eq_ofFn (List.ofFn_get _)

private theorem listTensor_cons (x : Fin q → Qbar) (word : List (Fin q → Qbar)) :
    rankOneListTensor (x :: word) = rankOneTensor (Fin.cons x word.get) := by
  apply tensor_eq_ofFn
  simp only [List.ofFn_cons, List.ofFn_get]

private theorem ofFn_finCycle (f : Fin n → Fin q → Qbar) (steps : Fin n) :
    List.ofFn (f ∘ finCycle steps) = (List.ofFn f).rotate steps.val := by
  apply List.ext_getElem
  · simp
  · intro i hleft hright
    rw [List.getElem_ofFn, List.getElem_rotate, List.getElem_ofFn]
    apply congrArg f
    apply Fin.ext
    simp [Fin.val_add]

/-- Rotate the ordered factor list of an already realized tensor. -/
theorem Realization.rotateList {F : Signature Qbar q} {r : ℕ} {allowExtras : Bool}
    (word : List (Fin q → Qbar)) (steps : ℕ)
    (realizes : Realization F (rankOneListTensor word) r allowExtras) :
    Realization F (rankOneListTensor (word.rotate steps)) r allowExtras := by
  by_cases empty : word = []
  · subst word
    simpa only [List.rotate_nil] using realizes
  · let shift : Fin word.length := ⟨steps % word.length, Nat.mod_lt _ (List.length_pos_of_ne_nil empty)⟩
    have eq : rankOneTensor (word.get ∘ finCycle shift) = rankOneListTensor (word.rotate steps) := by
      apply tensor_eq_ofFn
      rw [List.ofFn_get, ofFn_finCycle, List.ofFn_get]
      exact List.rotate_mod _ _
    rw [← eq]
    exact realizes.rotateFactors word.get shift

/-- Move the first boundary block past the last block by a cyclic shift. -/
theorem Realization.rotateListAppend {F : Signature Qbar q} {r : ℕ} {allowExtras : Bool}
    (a b : List (Fin q → Qbar)) (realizes : Realization F (rankOneListTensor (a ++ b)) r allowExtras) :
    Realization F (rankOneListTensor (b ++ a)) r allowExtras := by
  simpa only [List.rotate_append_length_eq] using realizes.rotateList (a ++ b) a.length

/-- Exchanging two consecutive blocks is a cyclic shift and preserves the
single constraint inside its realizing corolla. -/
theorem appendSwap_realization {allowExtras : Bool} (f : Fin n → Fin q → Qbar) (g : Fin m → Fin q → Qbar) :
    Realization (rankOneTensor (Fin.append f g)) (rankOneTensor (Fin.append g f)) 1 allowExtras := by
  let first := List.ofFn f
  let last := List.ofFn g
  have corr : Realization (rankOneListTensor (first ++ last)) (rankOneListTensor (first ++ last)) 1 allowExtras :=
    Realization.corolla _
  simpa only [first, last, ← List.ofFn_fin_append, rankOneListTensor_ofFn] using
    corr.rotateListAppend (List.ofFn f) (List.ofFn g)

private theorem swap_closed {a b : List (Fin q → Qbar)} (h : Closed (rankOneListTensor (a ++ b)) k) :
    Closed (rankOneListTensor (b ++ a)) k := by
  have localGadget := (Realization.corolla (allowExtras := true) (rankOneListTensor (b ++ a))).rotateListAppend b a
  simpa only [Nat.mul_one] using h.substitute localGadget

/-- Glue an initial and final list of equally many ports, in reverse order. -/
theorem Realization.joinLists {F : Signature Qbar q} {r s : ℕ} {allowExtras : Bool}
    (A B X Y : List (Fin q → Qbar)) (width : A.length = B.length)
    (left : Realization F (rankOneListTensor (A ++ X)) r allowExtras)
    (right : Realization F (rankOneListTensor (Y ++ B)) s allowExtras)
    (pairs : ∀ i, rankOnePairing (A.get i) (B.get (i.rev.cast width)) ≠ 0) :
    Realization F (rankOneListTensor (Y ++ X)) (r + s) allowExtras := by
  let B' := B.get ∘ Fin.cast width
  have hB : List.ofFn B' = B := by
    exact (List.ofFn_congr width.symm B.get).symm.trans (List.ofFn_get B)
  have leftEq : rankOneTensor (Fin.append A.get X.get) = rankOneListTensor (A ++ X) :=
    tensor_eq_ofFn (by simp only [List.ofFn_fin_append, List.ofFn_get])
  have rightEq : rankOneTensor (Fin.append Y.get B') = rankOneListTensor (Y ++ B) :=
    tensor_eq_ofFn (by simp only [List.ofFn_fin_append, List.ofFn_get, hB])
  have outputEq : rankOneTensor (Fin.append Y.get X.get) = rankOneListTensor (Y ++ X) :=
    tensor_eq_ofFn (by simp only [List.ofFn_fin_append, List.ofFn_get])
  rw [← leftEq] at left
  rw [← rightEq] at right
  rw [← outputEq]
  exact Realization.join A.get B' X.get Y.get left right pairs

private theorem delete_list (x : Fin q → Qbar) (word : List (Fin q → Qbar))
    (sum_ne : ∑ s, x s ≠ 0) (closed : Closed (rankOneListTensor word) k) :
    Closed (rankOneListTensor (x :: word)) k := by
  rw [listTensor_cons]
  exact closed.delete x word.get sum_ne

/-- Restore the same deleted leg in both periods. -/
theorem Closed.deleteDouble (x : Fin q → Qbar) (f : Fin n → Fin q → Qbar)
    (sum_ne : ∑ s, x s ≠ 0) (closed : Closed (rankOneTensor (Fin.append f f)) k) :
    Closed (rankOneTensor (Fin.append (Fin.cons x f) (Fin.cons x f))) k := by
  let word := List.ofFn f
  have h : Closed (rankOneListTensor (word ++ word)) k := by
    simpa only [word, ← List.ofFn_fin_append, rankOneListTensor_ofFn] using closed
  have first : Closed (rankOneListTensor ((x :: word) ++ word)) k := delete_list x _ sum_ne h
  have second : Closed (rankOneListTensor ((x :: word) ++ (x :: word))) k :=
    delete_list x _ sum_ne (swap_closed first)
  simpa only [word, ← List.ofFn_cons, ← List.ofFn_fin_append, rankOneListTensor_ofFn] using second

private theorem merge_list (x y : Fin q → Qbar) (word : List (Fin q → Qbar))
    (closed : Closed (rankOneListTensor ((x * y) :: word)) k) :
    Closed (rankOneListTensor (x :: y :: word)) k := by
  have after : rankOneListTensor (x :: y :: word) = rankOneTensor (Fin.cons x (Fin.cons y word.get)) := by
    apply tensor_eq_ofFn
    simp only [List.ofFn_cons, List.ofFn_get]
  rw [after]
  rw [listTensor_cons] at closed
  exact closed.merge x y word.get

/-- Split the corresponding merged factor in both periods. -/
theorem Closed.mergeDouble (x y : Fin q → Qbar) (f : Fin n → Fin q → Qbar)
    (closed : Closed (rankOneTensor (Fin.append (Fin.cons (x * y) f) (Fin.cons (x * y) f))) k) :
    Closed (rankOneTensor (Fin.append (Fin.cons x (Fin.cons y f)) (Fin.cons x (Fin.cons y f)))) k := by
  let word := List.ofFn f
  have h : Closed (rankOneListTensor (((x * y) :: word) ++ ((x * y) :: word))) k := by
    simpa only [word, ← List.ofFn_cons, ← List.ofFn_fin_append, rankOneListTensor_ofFn] using closed
  have first : Closed (rankOneListTensor ((x :: y :: word) ++ ((x * y) :: word))) k := merge_list x y _ h
  have second : Closed (rankOneListTensor ((x :: y :: word) ++ (x :: y :: word))) k :=
    merge_list x y _ (swap_closed first)
  simpa only [word, ← List.ofFn_cons, ← List.ofFn_fin_append, rankOneListTensor_ofFn] using second

/-- Moving the cyclic origin in each period has the same effect as moving the
boundary origin in the full doubled word. -/
theorem Closed.rotateDouble (f : Fin n → Fin q → Qbar) (steps : Fin n)
    (closed : Closed (rankOneTensor (Fin.append (f ∘ finCycle steps) (f ∘ finCycle steps))) k) :
    Closed (rankOneTensor (Fin.append f f)) k := by
  let word := List.ofFn f
  let first := word.take steps.val
  let last := word.drop steps.val
  have h : Closed (rankOneListTensor (word.rotate steps.val ++ word.rotate steps.val)) k := by
    dsimp only [word]
    rw [← ofFn_finCycle, ← List.ofFn_fin_append, rankOneListTensor_ofFn]
    exact closed
  have rotated : word.rotate steps.val = last ++ first :=
    List.rotate_eq_drop_append_take (by simp [word, steps.isLt.le])
  rw [rotated] at h
  have moved : Closed (rankOneListTensor (first ++ (last ++ first ++ last))) k :=
    swap_closed (a := last ++ first ++ last) (b := first) (by simpa only [List.append_assoc] using h)
  have restored : Closed (rankOneListTensor (word ++ word)) k := by
    rw [← List.take_append_drop steps.val word]
    simpa only [List.append_assoc] using moved
  simpa only [word, ← List.ofFn_fin_append, rankOneListTensor_ofFn] using restored

/-- Join the initial block in two copies and leave two periods of the remaining
block on the boundary. -/
theorem join_prefix_realization (X : Fin n → Fin q → Qbar) (Y : Fin m → Fin q → Qbar)
    (pair : ∀ i, rankOnePairing (X i) (X i.rev) ≠ 0) :
    Realization (rankOneTensor (Fin.append X Y)) (rankOneTensor (Fin.append Y Y)) 2 :=
  Realization.join X X Y Y (Realization.corolla _) (appendSwap_realization X Y) pair

theorem Closed.joinPrefix (X : Fin n → Fin q → Qbar) (Y : Fin m → Fin q → Qbar)
    (pair : ∀ i, rankOnePairing (X i) (X i.rev) ≠ 0)
    (closed : Closed (rankOneTensor (Fin.append Y Y)) k) :
    Closed (rankOneTensor (Fin.append X Y)) (2 * k) := by
  rw [Nat.mul_comm]
  exact closed.substitute (join_prefix_realization X Y pair)

/-- Close two copies whose ports pair nontrivially in opposite cyclic orders. -/
theorem Closed.joinAll (f : Fin n → Fin q → Qbar) (steps : Fin n)
    (pair : ∀ i, rankOnePairing (f i) ((f ∘ finCycle steps) i.rev) ≠ 0) :
    Closed (rankOneTensor f) 2 := by
  let empty : Fin 0 → Fin q → Qbar := Fin.elim0
  have leftEq : rankOneTensor (Fin.append f empty) = rankOneTensor f :=
    tensor_eq_ofFn (by rw [List.ofFn_fin_append, List.ofFn_zero, List.append_nil])
  have rightEq : rankOneTensor (Fin.append empty (f ∘ finCycle steps)) = rankOneTensor (f ∘ finCycle steps) :=
    tensor_eq_ofFn (by rw [List.ofFn_fin_append, List.ofFn_zero, List.nil_append])
  have left : Realization (rankOneTensor f) (rankOneTensor (Fin.append f empty)) 1 := by
    rw [leftEq]
    exact Realization.corolla (rankOneTensor f)
  have right : Realization (rankOneTensor f) (rankOneTensor (Fin.append empty (f ∘ finCycle steps))) 1 := by
    rw [rightEq]
    exact rotate_realization f steps
  exact (Realization.join f (f ∘ finCycle steps) empty empty left right pair).toClosed rfl
    ⟨Fin.elim0, by simp [rankOneTensor]⟩

end Undec.SingleConstraint.RankOneClosure
