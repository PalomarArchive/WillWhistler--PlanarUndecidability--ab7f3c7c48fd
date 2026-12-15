module

public import Undec.SingleConstraint.RankOneClosureWitness
public import Undec.SingleConstraint.RankOnePairings
public import Undec.Network.RankOneTensor

/-! Joining consecutive blocks of ports in opposite cyclic orders. -/

@[expose] public section

namespace Undec.SingleConstraint.RankOneClosure

open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Diagram.OrderedGadget
open Signature
open scoped BigOperators

variable {q : ℕ} {allowExtras : Bool}

theorem Realization.corolla (F : Signature Qbar q) : Realization F F 1 allowExtras :=
  ⟨vertexCorolla F, vertexCorolla_planar F, HasCopies.corolla F, 1, one_ne_zero, fun x => by simp⟩

private theorem assignment_reverse {a b : ℕ} (row : Fin b → Fin q) (column : Fin a → Fin q) :
    (rectangularOperatorAssignment a b row column ∘ Fin.cast (Nat.add_comm b a)) ∘
      (Fin.revPerm : Equiv.Perm (Fin (b + a))) = Fin.append row (column ∘ Fin.revPerm) := by
  funext i
  change (Fin.append column (row ∘ Fin.revPerm)) ((i.rev).cast (Nat.add_comm b a)) = _
  rw [Fin.cast_rev, Fin.append_rev]
  simp [Function.comp_def]

private theorem table_append {a b : ℕ} (f : Fin a → Fin q → Qbar) (g : Fin b → Fin q → Qbar)
    (x : Fin a → Fin q) (y : Fin b → Fin q) :
    (rankOneTensor (Fin.append f g)).table (Fin.append x y) =
      (∏ i, f i (x i)) * ∏ j, g j (y j) := by
  change (∏ i, Fin.append f g i (Fin.append x y i)) = _
  simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right]

private theorem paired_prod {b : ℕ} (f g : Fin b → Fin q → Qbar) (x : Fin b → Fin q) :
    (∏ i, f i (x i)) * (∏ i, g i (x i.rev)) = ∏ i, f i (x i) * g i.rev (x i) := by
  have reverse : (∏ i, g i (x i.rev)) = ∏ i, g i.rev (x i) := by
    apply Fintype.prod_equiv (Fin.revPerm : Equiv.Perm (Fin b))
    intro i
    simp
  rw [reverse, Finset.prod_mul_distrib]

set_option backward.isDefEq.respectTransparency false in
/-- Glue the initial block of the first gadget to the final block of the second.
The factors on each joined edge contribute their ordinary bilinear pairing. -/
theorem Realization.join {a b c r s : ℕ} {F : Signature Qbar q}
    (A B : Fin b → Fin q → Qbar) (X : Fin a → Fin q → Qbar) (Y : Fin c → Fin q → Qbar)
    (left : Realization F (rankOneTensor (Fin.append A X)) r allowExtras)
    (right : Realization F (rankOneTensor (Fin.append Y B)) s allowExtras)
    (pair : ∀ i, rankOnePairing (A i) (B i.rev) ≠ 0) :
    Realization F (rankOneTensor (Fin.append Y X)) (r + s) allowExtras := by
  classical
  obtain ⟨first, pf, cf, u, hu, evalFirst⟩ := left
  obtain ⟨second, ps, cs, v, hv, evalSecond⟩ := right
  let first' : OrderedGadget Qbar q (a + b) := first.castPortCount (Nat.add_comm b a)
  let second' : OrderedGadget Qbar q (b + c) := second.castPortCount (Nat.add_comm c b)
  let joined := first'.rectangularVerticalCompose second'
  let scalar := u * v * ∏ i, rankOnePairing (A i) (B i.rev)
  refine ⟨joined.castPortCount (Nat.add_comm a c), castPortCount_isComponentwiseOuterPlane _ _
    (rectangularVerticalCompose_isComponentwiseOuterPlane _ _
      (castPortCount_isComponentwiseOuterPlane _ _ pf) (castPortCount_isComponentwiseOuterPlane _ _ ps)),
    ((cf.cast _).rectangular (cs.cast _)).cast _, scalar,
    mul_ne_zero (mul_ne_zero hu hv) (Finset.prod_ne_zero_iff.mpr fun i _ => pair i), ?_⟩
  intro x
  change Fin (c + a) → Fin q at x
  let y := x ∘ Fin.cast (Nat.add_comm a c)
  let row := rectangularOperatorRow a c y
  let col := rectangularOperatorColumn a c y
  have split : rectangularOperatorAssignment a c row col = y := rectangularOperatorAssignment_split _ _ _
  have reverse : x = rectangularOperatorAssignment a c row col ∘ Fin.cast (Nat.add_comm c a) := by
    rw [split]
    funext i
    rfl
  have outer : x ∘ (Fin.revPerm : Equiv.Perm (Fin (c + a))) = Fin.append row (col ∘ Fin.revPerm) :=
    congrArg (fun z => z ∘ (Fin.revPerm : Equiv.Perm (Fin (c + a)))) reverse |>.trans (assignment_reverse _ _)
  rw [evaluate_castPortCount]
  change joined.evaluate y = scalar * (rankOneTensor (Fin.append Y X)).table
    (x ∘ (Fin.revPerm : Equiv.Perm (Fin (c + a))))
  rw [outer, ← split, evaluate_rectangularVerticalCompose_operator, table_append]
  let endValue := (∏ i, Y i (row i)) * ∏ i, X i (col i.rev)
  let term (i : Fin b) (z : Fin q) := A i z * B i.rev z
  have entry (middle : Fin b → Fin q) :
      first'.evaluate (rectangularOperatorAssignment a b middle col) *
        second'.evaluate (rectangularOperatorAssignment b c row middle) =
      (u * v * endValue) * ∏ i, term i (middle i) := by
    dsimp only [first', second']
    rw [evaluate_castPortCount, evaluate_castPortCount, evalFirst, evalSecond]
    change (u * (rankOneTensor (Fin.append A X)).table
      ((rectangularOperatorAssignment a b middle col ∘ Fin.cast (Nat.add_comm b a)) ∘
        (Fin.revPerm : Equiv.Perm (Fin (b + a))))) *
        (v * (rankOneTensor (Fin.append Y B)).table
          ((rectangularOperatorAssignment b c row middle ∘ Fin.cast (Nat.add_comm c b)) ∘
            (Fin.revPerm : Equiv.Perm (Fin (c + b))))) = _
    rw [assignment_reverse, assignment_reverse, table_append, table_append]
    unfold endValue term
    rw [← paired_prod A B middle]
    simp only [Function.comp_apply, Fin.revPerm_apply]
    ring
  simp only [entry, ← Finset.mul_sum, ← Fintype.prod_sum term]
  unfold scalar endValue term rankOnePairing
  simp only [Function.comp_apply, Fin.revPerm_apply]
  ring

end Undec.SingleConstraint.RankOneClosure
