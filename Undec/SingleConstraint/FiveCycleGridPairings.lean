module

public import Undec.SingleConstraint.RankOneFiveCycleValues
public import Undec.SingleConstraint.RankOnePairings

/-! The equality contractions between neighboring five-cycle squares. -/

@[expose] public section

namespace Undec.SingleConstraint

open scoped BigOperators

private theorem residue_apply (x : Fin 5) : ZMod.finEquiv 5 x = (x.val : ZMod 5) := by
  apply ZMod.val_injective 5
  change x.val = ((x.val : ℕ) : ZMod 5).val
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt]

private theorem sum_indicator_pair (i j : ZMod 5) :
    (∑ x : ZMod 5, (if x = i then (1 : Qbar) else 0) * (if x = j then 1 else 0)) =
      if i = j then 1 else 0 := by
  simp [eq_comm]

/-- The bilinear pairing expands into the four intersections of the signed point indicators. -/
theorem rankOnePairing_cycleDifference (i j : ZMod 5) :
    rankOnePairing (cycleDifference i) (cycleDifference j) =
      ((if i = j then 1 else 0) - (if i + 2 = j then 1 else 0)) -
        ((if i = j + 2 then 1 else 0) - (if i + 2 = j + 2 then 1 else 0)) := by
  let term (x : ZMod 5) : Qbar :=
    ((if x = i then 1 else 0) - (if x = i + 2 then 1 else 0)) *
      ((if x = j then 1 else 0) - (if x = j + 2 then 1 else 0))
  calc
    _ = ∑ x : Fin 5, term (ZMod.finEquiv 5 x) :=
      Finset.sum_congr rfl fun x _ => by rw [residue_apply]; rfl
    _ = ∑ x : ZMod 5, term x := Equiv.sum_comp (ZMod.finEquiv 5).toEquiv term
    _ = _ := by
      simp only [term, sub_mul, mul_sub, Finset.sum_sub_distrib, sum_indicator_pair]

theorem rankOnePairing_cycleDifference_self (a : ZMod 5) :
    rankOnePairing (cycleDifference a) (cycleDifference a) = 2 := by
  simpa only [rankOnePairing, pow_two] using cycleDifference_sq_sum a

theorem rankOnePairing_cycleDifference_add_two (a : ZMod 5) :
    rankOnePairing (cycleDifference a) (cycleDifference (a + 2)) = -1 := by
  have diff : a ≠ a + 2 := fun h =>
    (by decide : (0 : ZMod 5) ≠ 2) (add_left_cancel (by simpa only [add_zero] using h))
  have diff_four : a ≠ a + 2 + 2 := fun h =>
    (by decide : (0 : ZMod 5) ≠ 2 + 2) (add_left_cancel (by simpa only [add_zero, add_assoc] using h))
  simp [rankOnePairing_cycleDifference, diff, diff_four, show (2 : ZMod 5) ≠ 0 by decide]

local notation "D" => cycleDifference

/-- The two horizontal sides have matching row phases and meet in opposite orders. -/
theorem fiveCycleGrid_horizontal_pairings (a : ZMod 5) :
    List.zipWith rankOnePairing [D a, D (a + 1), D (a + 2)] [D a, D (a + 1), D (a + 2)].reverse =
      [-1, 2, -1] := by
  change [rankOnePairing (D a) (D (a + 2)), rankOnePairing (D (a + 1)) (D (a + 1)),
    rankOnePairing (D (a + 2)) (D a)] = [-1, 2, -1]
  rw [rankOnePairing_comm (D (a + 2)) (D a)]
  simp only [rankOnePairing_cycleDifference_self, rankOnePairing_cycleDifference_add_two]

/-- Each column in two successive rows contributes the ordered pair `[-1, 2]`. -/
theorem fiveCycleGrid_vertical_pairings (a : ZMod 5) (width : ℕ) :
    List.zipWith rankOnePairing (List.replicate width [D (a + 3), D (a + 4)]).flatten
        (List.replicate width [D (a + 4), D a]).flatten.reverse =
      (List.replicate width [-1, 2]).flatten := by
  rw [List.reverse_flatten, List.map_replicate, List.reverse_replicate]
  change List.zipWith rankOnePairing (List.replicate width [D (a + 3), D (a + 4)]).flatten
    (List.replicate width [D a, D (a + 4)]).flatten = _
  have wraps : a + 3 + 2 = a := by rw [add_assoc, show (3 : ZMod 5) + 2 = 0 by decide, add_zero]
  have first : rankOnePairing (D (a + 3)) (D a) = -1 := by
    simpa only [wraps] using rankOnePairing_cycleDifference_add_two (a + 3)
  induction width with
  | zero => rfl
  | succ width ih =>
      simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append,
        List.zipWith_cons_cons, ih, first, rankOnePairing_cycleDifference_self]

private theorem forall₂_pairings_of_product {q : ℕ} {xs ys : List (Fin q → Qbar)}
    (same : xs.length = ys.length) (nz : (List.zipWith rankOnePairing xs ys).prod ≠ 0) :
    List.Forall₂ (fun x y => rankOnePairing x y ≠ 0) xs ys := by
  induction xs generalizing ys with
  | nil =>
      have empty : ys = [] := List.length_eq_zero_iff.mp same.symm
      subst ys
      exact .nil
  | cons x xs ih =>
      cases ys with
      | nil => simp at same
      | cons y ys =>
          have both : rankOnePairing x y ≠ 0 ∧ (List.zipWith rankOnePairing xs ys).prod ≠ 0 :=
            mul_ne_zero_iff.mp nz
          exact .cons both.1 (ih (by simpa only [List.length_cons, Nat.succ_inj] using same) both.2)

theorem fiveCycleGrid_horizontal_pairings_ne_zero (a : ZMod 5) :
    List.Forall₂ (fun x y => rankOnePairing x y ≠ 0) [D a, D (a + 1), D (a + 2)]
      [D a, D (a + 1), D (a + 2)].reverse := by
  apply forall₂_pairings_of_product (by simp)
  rw [fiveCycleGrid_horizontal_pairings]
  norm_num

theorem fiveCycleGrid_vertical_pairing_product (a : ZMod 5) (width : ℕ) :
    (List.zipWith rankOnePairing (List.replicate width [D (a + 3), D (a + 4)]).flatten
      (List.replicate width [D (a + 4), D a]).flatten.reverse).prod = (-2 : Qbar) ^ width := by
  rw [fiveCycleGrid_vertical_pairings, List.prod_flatten, List.map_replicate, List.prod_replicate]
  norm_num

theorem fiveCycleGrid_vertical_pairings_ne_zero (a : ZMod 5) (width : ℕ) :
    List.Forall₂ (fun x y => rankOnePairing x y ≠ 0)
      (List.replicate width [D (a + 3), D (a + 4)]).flatten
      (List.replicate width [D (a + 4), D a]).flatten.reverse := by
  apply forall₂_pairings_of_product (by simp [List.length_flatten])
  rw [fiveCycleGrid_vertical_pairing_product]
  exact pow_ne_zero _ (by norm_num)

end Undec.SingleConstraint
