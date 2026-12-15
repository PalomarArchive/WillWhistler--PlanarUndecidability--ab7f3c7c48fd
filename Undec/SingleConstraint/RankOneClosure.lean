module

public import Undec.SingleConstraint.RankOneSubstitution
public import Undec.Network.RankOneTensor

/-! Local planar gadgets for cyclic rotation, deletion, and merging. -/

@[expose] public section

namespace Undec.SingleConstraint.RankOneClosure

open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Diagram.OrderedGadget
open Signature
open scoped BigOperators

variable {q n k : ℕ}

private theorem eval_rankOneCorolla (f : Fin n → Fin q → Qbar) (a : Fin n → Fin q) :
    (vertexCorolla (rankOneTensor f)).evaluate a =
      (rankOneTensor f).table (a ∘ (Fin.revPerm : Equiv.Perm (Fin n))) :=
  evaluate_vertexCorolla (rankOneTensor f) a

private theorem eval_equalityCorolla (a : Fin n → Fin q) :
    (vertexCorolla (equality Qbar q n)).evaluate a =
      (equality Qbar q n).table (a ∘ (Fin.revPerm : Equiv.Perm (Fin n))) :=
  evaluate_vertexCorolla (equality Qbar q n) a

set_option backward.isDefEq.respectTransparency false in
/-- Moving the boundary origin realizes the corresponding cyclic shift of the factors. -/
theorem Realization.rotateFactors {F : Signature Qbar q} {allowExtras : Bool}
    (f : Fin n → Fin q → Qbar) (steps : Fin n)
    (realizes : Realization F (rankOneTensor f) k allowExtras) :
    Realization F (rankOneTensor (f ∘ finCycle steps)) k allowExtras := by
  obtain ⟨diagram, plane, copies, scalar, nonzero, value⟩ := realizes
  let g : OrderedGadget Qbar q n := diagram
  refine ⟨g.rotateExternalN steps.val, rotateExternalN_isComponentwiseOuterPlane _ _ plane,
    copies.rotate _, scalar, nonzero, ?_⟩
  intro x
  change Fin n → Fin q at x
  dsimp only [g]
  rw [evaluate_rotateExternalN, rotateAssignmentN_eq_finCycle, value]
  apply congrArg (scalar * ·)
  have : NeZero n := steps.neZero
  unfold rankOneTensor
  apply Fintype.prod_equiv (finCycle steps).symm
  intro i
  simp only [Function.comp_apply, Fin.revPerm_apply, Equiv.apply_symm_apply]
  exact congrArg (fun j => f i (x j)) (Fin.rev_sub i steps).symm

/-- The cyclically shifted factor list is realized by the original corolla. -/
theorem rotate_realization {allowExtras : Bool} (f : Fin n → Fin q → Qbar) (steps : Fin n) :
    Realization (rankOneTensor f) (rankOneTensor (f ∘ finCycle steps)) 1 allowExtras := by
  apply Realization.rotateFactors f steps
  exact ⟨vertexCorolla _, vertexCorolla_planar _, HasCopies.corolla _, 1, one_ne_zero, fun x => by simp⟩

theorem Closed.rotate (f : Fin n → Fin q → Qbar) (steps : Fin n)
    (closed : Closed (rankOneTensor (f ∘ finCycle steps)) k) : Closed (rankOneTensor f) k := by
  simpa only [Nat.mul_one] using closed.substitute (rotate_realization f steps)

private theorem rect_reverse_one (row : Fin 1 → Fin q) (column : Fin n → Fin q) :
    (rectangularOperatorAssignment n 1 row column ∘ Fin.revPerm) =
      Fin.cons (row 0) (column ∘ Fin.revPerm) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · have zero : (0 : Fin (n + 1)).rev = Fin.natAdd n (Fin.revPerm (0 : Fin 1)) := by
      apply Fin.ext
      simp
    change rectangularOperatorAssignment n 1 row column ((0 : Fin (n + 1)).rev) = row 0
    rw [zero, rectangularOperatorAssignment_row]
  · simp only [Function.comp_apply, Fin.revPerm_apply, Fin.rev_succ, Fin.cons_succ]
    exact rectangularOperatorAssignment_column _ _ _ _ j.rev

private theorem rect_reverse_two (row : Fin 2 → Fin q) (column : Fin n → Fin q) :
    (rectangularOperatorAssignment n 2 row column ∘ Fin.revPerm) =
      Fin.cons (row 0) (Fin.cons (row 1) (column ∘ Fin.revPerm)) := by
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun t => ?_) j) i
  · have zero : (0 : Fin (n + 2)).rev = Fin.natAdd n (Fin.revPerm (0 : Fin 2)) := by
      apply Fin.ext
      simp
    change rectangularOperatorAssignment n 2 row column ((0 : Fin (n + 2)).rev) = row 0
    rw [zero, rectangularOperatorAssignment_row]
  · have one : (Fin.succ (0 : Fin (n + 1))).rev = Fin.natAdd n (Fin.revPerm (1 : Fin 2)) := by
      apply Fin.ext
      simp [Fin.val_rev]
    change rectangularOperatorAssignment n 2 row column (Fin.succ (0 : Fin (n + 1))).rev = row 1
    rw [one, rectangularOperatorAssignment_row]
  · simp only [Function.comp_apply, Fin.revPerm_apply, Fin.rev_succ, Fin.cons_succ]
    exact rectangularOperatorAssignment_column _ _ _ _ t.rev

private theorem rankOne_cons (x : Fin q → Qbar) (f : Fin n → Fin q → Qbar)
    (a : Fin (n + 1) → Fin q) :
    (rankOneTensor (Fin.cons x f)).table a = x (a 0) * (rankOneTensor f).table (a ∘ Fin.succ) := by
  simp only [rankOneTensor, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Function.comp_apply]

set_option backward.isDefEq.respectTransparency false in
/-- Attaching a unary equality restores the deleted port and multiplies the tensor
by the sum of the deleted factor. -/
theorem delete_realization (x : Fin q → Qbar) (f : Fin n → Fin q → Qbar)
    (sum_ne : ∑ s, x s ≠ 0) : Realization (rankOneTensor (Fin.cons x f)) (rankOneTensor f) 1 := by
  let first : OrderedGadget Qbar q (n + 1) := vertexCorolla (rankOneTensor (Fin.cons x f))
  let second : OrderedGadget Qbar q (1 + 0) := vertexCorolla (equality Qbar q 1)
  let g := rectangularVerticalCompose (a := n) (b := 1) (c := 0) first second
  refine ⟨g, rectangularVerticalCompose_isComponentwiseOuterPlane _ _
    (vertexCorolla_planar _) (vertexCorolla_planar _),
    (HasCopies.corolla _).rectangular (HasCopies.equalityCorolla _ _), _, sum_ne, ?_⟩
  intro a
  change Fin n → Fin q at a
  let row : Fin 0 → Fin q := Fin.elim0
  have assignment : rectangularOperatorAssignment n 0 row a = a := by
    funext i
    exact rectangularOperatorAssignment_column _ _ _ _ i
  conv_lhs => rw [← assignment]
  dsimp only [g]
  rw [evaluate_rectangularVerticalCompose_operator]
  have tensor (middle : Fin 1 → Fin q) :
      first.evaluate (rectangularOperatorAssignment n 1 middle a) *
        second.evaluate (rectangularOperatorAssignment 1 0 row middle) =
      x (middle 0) * (rankOneTensor f).table (a ∘ Fin.revPerm) := by
    dsimp only [first, second]
    rw [eval_rankOneCorolla, rect_reverse_one, rankOne_cons, eval_equalityCorolla]
    simp [equality]
    left
    rfl
  simp_rw [tensor]
  rw [← Finset.sum_mul]
  congr 1
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin q)) _ _ (fun _ => rfl)

theorem Closed.delete (x : Fin q → Qbar) (f : Fin n → Fin q → Qbar)
    (sum_ne : ∑ s, x s ≠ 0) (closed : Closed (rankOneTensor f) k) :
    Closed (rankOneTensor (Fin.cons x f)) k := by
  simpa only [Nat.mul_one] using closed.substitute (delete_realization x f sum_ne)

set_option backward.isDefEq.respectTransparency false in
private theorem ternary_operator (middle : Fin 2 → Fin q) (row : Fin 1 → Fin q) :
    (vertexCorolla (equality Qbar q 3)).evaluate (rectangularOperatorAssignment 2 1 row middle) =
      if middle = fun _ => row 0 then 1 else 0 := by
  rw [eval_equalityCorolla, rect_reverse_one]
  let assignment : Fin 3 → Fin q := Fin.cons (row 0) (middle ∘ (Fin.revPerm : Equiv.Perm (Fin 2)))
  have monochromatic : (∀ i j, assignment i = assignment j) ↔ middle = fun _ => row 0 := by
    constructor
    · intro h
      funext i
      simpa [assignment] using h i.rev.succ 0
    · intro eq i j
      have constant (i : Fin 3) : assignment i = row 0 := by
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [assignment]
        · simp [assignment, eq]
      exact (constant i).trans (constant j).symm
  change (if ∀ i j, assignment i = assignment j then (1 : Qbar) else 0) = _
  simp only [monochromatic]

set_option backward.isDefEq.respectTransparency false in
/-- Ternary equality splits the merged leg back into two consecutive legs. -/
theorem merge_realization (x y : Fin q → Qbar) (f : Fin n → Fin q → Qbar) :
    Realization (rankOneTensor (Fin.cons x (Fin.cons y f)))
      (rankOneTensor (Fin.cons (x * y) f)) 1 := by
  classical
  let first : OrderedGadget Qbar q (n + 2) := vertexCorolla (rankOneTensor (Fin.cons x (Fin.cons y f)))
  let second : OrderedGadget Qbar q (2 + 1) := vertexCorolla (equality Qbar q 3)
  let g := rectangularVerticalCompose (a := n) (b := 2) (c := 1) first second
  refine ⟨g, rectangularVerticalCompose_isComponentwiseOuterPlane _ _
    (vertexCorolla_planar _) (vertexCorolla_planar _),
    (HasCopies.corolla _).rectangular (HasCopies.equalityCorolla _ _), 1, one_ne_zero, ?_⟩
  intro a
  change Fin (n + 1) → Fin q at a
  change g.evaluate a = 1 * (rankOneTensor (Fin.cons (x * y) f)).table
    (a ∘ (Fin.revPerm : Equiv.Perm (Fin (n + 1))))
  let row := rectangularOperatorRow n 1 a
  let column := rectangularOperatorColumn n 1 a
  have assignment : rectangularOperatorAssignment n 1 row column = a :=
    rectangularOperatorAssignment_split _ _ _
  dsimp only [g]
  rw [← assignment, evaluate_rectangularVerticalCompose_operator, one_mul, rect_reverse_one]
  dsimp only [first, second]
  simp_rw [eval_rankOneCorolla, rect_reverse_two, ternary_operator]
  rw [Finset.sum_eq_single (fun _ => row 0)]
  · rw [ite_eq_left rfl, mul_one, rankOne_cons, rankOne_cons, rankOne_cons]
    simp [mul_assoc]
  · intro middle _ different
    rw [ite_eq_right different, mul_zero]
  · simp

theorem Closed.merge (x y : Fin q → Qbar) (f : Fin n → Fin q → Qbar)
    (closed : Closed (rankOneTensor (Fin.cons (x * y) f)) k) :
    Closed (rankOneTensor (Fin.cons x (Fin.cons y f))) k := by
  simpa only [Nat.mul_one] using closed.substitute (merge_realization x y f)

end Undec.SingleConstraint.RankOneClosure
