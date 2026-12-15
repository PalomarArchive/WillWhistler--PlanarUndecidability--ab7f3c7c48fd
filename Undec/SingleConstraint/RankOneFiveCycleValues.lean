module

public import Undec.Network.RankOneTensor

/-! The signed rank-one tensor on two cycles of five ports. -/

@[expose] public section

namespace Undec.SingleConstraint

open scoped BigOperators

private abbrev residueEquiv : Fin 5 ≃ ZMod 5 := (ZMod.finEquiv 5).toEquiv

private theorem residueEquiv_apply (x : Fin 5) : residueEquiv x = (x.val : ZMod 5) := by
  apply ZMod.val_injective 5
  change x.val = ((x.val : ℕ) : ZMod 5).val
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt]

/-- The difference of point indicators at `i` and `i + 2`, read modulo five. -/
noncomputable def cycleDifference (i : ZMod 5) (x : Fin 5) : Qbar :=
  (if (x.val : ZMod 5) = i then 1 else 0) - (if (x.val : ZMod 5) = i + 2 then 1 else 0)

private theorem cycle_add_two_ne (i : ZMod 5) : i + 2 ≠ i := by
  intro h
  exact (by decide : (2 : ZMod 5) ≠ 0) (add_left_cancel (h.trans (add_zero i).symm))

theorem cycleDifference_eq_one (i : ZMod 5) (x : Fin 5) (h : (x.val : ZMod 5) = i) :
    cycleDifference i x = 1 := by
  simp [cycleDifference, h, (cycle_add_two_ne i).symm]

theorem cycleDifference_eq_neg_one (i : ZMod 5) (x : Fin 5) (h : (x.val : ZMod 5) = i + 2) :
    cycleDifference i x = -1 := by
  have first : (x.val : ZMod 5) ≠ i := fun e => cycle_add_two_ne i (h.symm.trans e)
  simp only [cycleDifference, ite_eq_right first, ite_eq_left h, zero_sub]

theorem cycleDifference_ne_zero_iff (i : ZMod 5) (x : Fin 5) :
    cycleDifference i x ≠ 0 ↔ (x.val : ZMod 5) = i ∨ (x.val : ZMod 5) = i + 2 := by
  by_cases first : (x.val : ZMod 5) = i
  · simp [cycleDifference_eq_one i x first, first]
  by_cases second : (x.val : ZMod 5) = i + 2
  · simp [cycleDifference_eq_neg_one i x second, second]
  · simp [cycleDifference, first, second]

theorem cycleDifference_sum (i : ZMod 5) : (∑ x : Fin 5, cycleDifference i x) = 0 := by
  let term (r : ZMod 5) : Qbar := (if r = i then 1 else 0) - (if r = i + 2 then 1 else 0)
  calc
    _ = ∑ x : Fin 5, term (residueEquiv x) :=
      Finset.sum_congr rfl fun x _ => by rw [residueEquiv_apply]; rfl
    _ = ∑ r : ZMod 5, term r := Equiv.sum_comp residueEquiv term
    _ = 0 := by simp [term, Finset.sum_sub_distrib]

theorem cycleDifference_sq_sum (i : ZMod 5) : (∑ x : Fin 5, cycleDifference i x ^ 2) = 2 := by
  let term (r : ZMod 5) : Qbar := (if r = i then 1 else 0) + (if r = i + 2 then 1 else 0)
  have square (x : Fin 5) : cycleDifference i x ^ 2 = term (residueEquiv x) := by
    rw [residueEquiv_apply]
    by_cases first : (x.val : ZMod 5) = i
    · simp [cycleDifference_eq_one i x first, term, first, (cycle_add_two_ne i).symm]
    by_cases second : (x.val : ZMod 5) = i + 2
    · simp only [cycleDifference_eq_neg_one i x second, term, ite_eq_right first, ite_eq_left second,
        zero_add, neg_sq, one_pow]
    · simp [cycleDifference, term, first, second]
  calc
    _ = ∑ x : Fin 5, term (residueEquiv x) := Finset.sum_congr rfl fun x _ => square x
    _ = ∑ r : ZMod 5, term r := Equiv.sum_comp residueEquiv term
    _ = 2 := by norm_num [term, Finset.sum_add_distrib]

/-- The `p`th tensor power of the ordered five-cycle of differences. -/
noncomputable def fiveCyclePower (p : ℕ) : Signature Qbar 5 :=
  Signature.rankOneTensor (fun i : Fin (5 * p) => cycleDifference (i.val : ZMod 5))

/-- Five successive difference factors, followed by the same five in the same order. -/
noncomputable def fiveCycleTensor : Signature Qbar 5 := fiveCyclePower 2

@[simp] theorem fiveCycleTensor_arity : fiveCycleTensor.arity = 10 := rfl

theorem fiveCycleTensor_table (x : Fin 10 → Fin 5) :
    fiveCycleTensor.table x = ∏ i, cycleDifference (i.val : ZMod 5) (x i) := rfl

private theorem signedProduct_mem {ι : Type*} (s : Finset ι) (f : ι → Qbar)
    (members : ∀ i ∈ s, f i ∈ ({0, 1, -1} : Set Qbar)) :
    (∏ i ∈ s, f i) ∈ ({0, 1, -1} : Set Qbar) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    have head := members i (Finset.mem_insert_self _ _)
    have tail := ih (fun j hj => members j (Finset.mem_insert_of_mem hj))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at head tail ⊢
    rcases head with head | head | head <;> rcases tail with tail | tail | tail <;> simp [head, tail]

theorem fiveCyclePower_entries (p : ℕ) (x : Fin (5 * p) → Fin 5) :
    (fiveCyclePower p).table x ∈ ({0, 1, -1} : Set Qbar) := by
  change (∏ i, cycleDifference (i.val : ZMod 5) (x i)) ∈ ({0, 1, -1} : Set Qbar)
  apply signedProduct_mem
  intro i _
  by_cases first : ((x i).val : ZMod 5) = (i.val : ZMod 5)
  · simp [cycleDifference_eq_one _ _ first]
  by_cases second : ((x i).val : ZMod 5) = (i.val : ZMod 5) + 2
  · simp [cycleDifference_eq_neg_one _ _ second]
  · simp [cycleDifference, first, second]

theorem fiveCycleTensor_entries (x : Fin 10 → Fin 5) :
    fiveCycleTensor.table x ∈ ({0, 1, -1} : Set Qbar) :=
  fiveCyclePower_entries 2 x

theorem fiveCyclePower_real (emb : Qbar →ₐ[ℚ] ℂ) (p : ℕ) (x : Fin (5 * p) → Fin 5) :
    (emb ((fiveCyclePower p).table x)).im = 0 := by
  have entries := fiveCyclePower_entries p x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at entries
  rcases entries with zero | one | neg
  · rw [zero, map_zero, Complex.zero_im]
  · rw [one, map_one, Complex.one_im]
  · rw [neg, map_neg, map_one, Complex.neg_im, Complex.one_im, neg_zero]

/-- Giving every port its own residue gives the entry one. -/
theorem fiveCyclePower_entry_one (p : ℕ) :
    (fiveCyclePower p).table (fun i : Fin (5 * p) => (ZMod.finEquiv 5).symm (i.val : ZMod 5)) = 1 := by
  change (∏ i : Fin (5 * p), cycleDifference (i.val : ZMod 5)
    ((ZMod.finEquiv 5).symm (i.val : ZMod 5))) = 1
  refine Finset.prod_eq_one fun i _ => cycleDifference_eq_one _ _ ?_
  exact (residueEquiv_apply _).symm.trans (Equiv.apply_symm_apply residueEquiv _)

theorem fiveCycleTensor_entry_one :
    fiveCycleTensor.table (fun i : Fin 10 => (ZMod.finEquiv 5).symm (i.val : ZMod 5)) = 1 :=
  fiveCyclePower_entry_one 2

theorem fiveCyclePower_nonzero (p : ℕ) : (fiveCyclePower p).table ≠ 0 := by
  intro zero
  have value := fiveCyclePower_entry_one p
  rw [zero] at value
  exact zero_ne_one value

theorem fiveCycleTensor_nonzero : fiveCycleTensor.table ≠ 0 := fiveCyclePower_nonzero 2

end Undec.SingleConstraint
