module

public import Undec.Network.FourierLettering
public import Undec.Network.Switch

/-! The eight-port selector for a two-block Fourier lettering. -/

@[expose] public section

namespace Undec.Fourier

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- The two noncrossing pairings of the four payload ports, followed by the selection pairs. -/
def selectorPorts (nested : Bool) : Fin 4 × Fin 2 ≃ Fin 8 :=
  finProdFinEquiv.trans (if nested then (Equiv.swap 1 3).trans (Equiv.swap 1 2) else Equiv.refl _)

/-- The payload pairs are unrestricted. The two selecting pairs use different blocks. -/
def selectorBlock (m n : ℕ) [NeZero m] [NeZero n] (nested : Bool) (j : Fin 4) (x : Fin (m + n)) : Bool :=
  let left := ((blockNumber m n).symm x).isLeft
  if j = 2 then left == nested else if j = 3 then left == !nested else true

/-- Test a selector pairing and its two block restrictions. -/
def selectorTerm (nested : Bool) (x : Fin 8 → Fin (m + n)) : Bool :=
  decide (∀ j : Fin 4, x (selectorPorts nested (j, 0)) = x (selectorPorts nested (j, 1)) ∧
    selectorBlock m n nested j (x (selectorPorts nested (j, 0))) = true)

/-- The selector table takes only the integer values zero and one. -/
def selectorEntry (x : Fin 8 → Fin (m + n)) : ℕ :=
  if selectorTerm (m := m) (n := n) true x || selectorTerm (m := m) (n := n) false x then 1 else 0

/-- The eight-port selector before joining its two selecting pairs. -/
noncomputable def selector (m n : ℕ) [NeZero m] [NeZero n] : Signature Qbar (m + n) where
  arity := 8
  table := fun x => selectorEntry (m := m) (n := n) x

private theorem selectorTerm_disjoint (x : Fin 8 → Fin (m + n)) :
    ¬ (selectorTerm (m := m) (n := n) true x = true ∧ selectorTerm (m := m) (n := n) false x = true) := by
  intro h
  have hleft := (of_decide_eq_true h.1 2).2
  have hright := (of_decide_eq_true h.2 2).2
  have first : selectorPorts true (2, 0) = 4 := by decide
  have second : selectorPorts false (2, 0) = 4 := by decide
  simp [selectorBlock, first] at hleft
  simp [selectorBlock, second, hleft] at hright

/-- An equality pair with an optional restriction to one block. -/
noncomputable def selectorPairEntry (nested : Bool) (j : Fin 4) (a b : Fin (m + n)) : Qbar :=
  if a = b ∧ selectorBlock m n nested j a = true then 1 else 0

private theorem selectorTerm_eq_prod (nested : Bool) (x : Fin 8 → Fin (m + n)) :
    (if selectorTerm (m := m) (n := n) nested x then (1 : Qbar) else 0) =
      ∏ j : Fin 4, selectorPairEntry nested j
        (x (selectorPorts nested (j, 0))) (x (selectorPorts nested (j, 1))) := by
  classical
  unfold selectorTerm
  split
  · rename_i ht
    have supports := of_decide_eq_true ht
    symm
    exact Finset.prod_eq_one fun j _ => ite_eq_left (supports j)
  · rename_i ht
    have missing : ∃ j : Fin 4, ¬ (x (selectorPorts nested (j, 0)) = x (selectorPorts nested (j, 1)) ∧
        selectorBlock m n nested j (x (selectorPorts nested (j, 0))) = true) :=
      not_forall.mp (fun hs => ht (decide_eq_true hs))
    obtain ⟨j, hj⟩ := missing
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)).symm

/-- The selector separates into its two products of restricted or unrestricted pairings. -/
theorem selector_table_eq_pairings (x : Fin 8 → Fin (m + n)) :
    (selector m n).table x =
      (∏ j : Fin 4, selectorPairEntry true j (x (selectorPorts true (j, 0))) (x (selectorPorts true (j, 1)))) +
      ∏ j : Fin 4, selectorPairEntry false j (x (selectorPorts false (j, 0))) (x (selectorPorts false (j, 1))) := by
  rw [← selectorTerm_eq_prod, ← selectorTerm_eq_prod]
  by_cases ht : selectorTerm (m := m) (n := n) true x = true
  · have hf : selectorTerm (m := m) (n := n) false x = false :=
      Bool.eq_false_iff.mpr fun h => selectorTerm_disjoint x ⟨ht, h⟩
    simp [selector, selectorEntry, ht, hf]
  · simp [selector, selectorEntry, Bool.eq_false_iff.mpr ht]

/-- The four-argument loop payload, the sum of its two planar pairings. -/
noncomputable def loopPayload (q : ℕ) : Signature Qbar q where
  arity := 4
  table := fun x => (if x 0 = x 3 ∧ x 1 = x 2 then 1 else 0) +
    if x 0 = x 1 ∧ x 2 = x 3 then 1 else 0

private theorem selectorPairEntry_eval (nested : Bool) (j : Fin 4) (l r : Fin (m + n) → Qbar) :
    (∑ x : Fin 2 → Fin (m + n), selectorPairEntry nested j (x 0) (x 1) * (l (x 0) * r (x 1))) =
    ∑ y : Fin (m + n), if selectorBlock m n nested j y then l y * r y else 0 := by
  let f (y : Fin (m + n)) := if selectorBlock m n nested j y then l y else 0
  have evaluate := Lettering.equality_onLetters (by decide : 0 < 2) ![f, r]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at evaluate
  calc
    _ = (equality Qbar (m + n) 2).onLetters ![f, r] := by
      unfold Signature.onLetters
      refine Finset.sum_congr rfl fun x _ => ?_
      change Fin 2 → Fin (m + n) at x
      have h : (∀ i j : Fin 2, x i = x j) ↔ x 0 = x 1 := by
        constructor
        · exact fun h => h 0 1
        · intro h i j
          fin_cases i <;> fin_cases j <;> simp [h]
      have heq : (equality Qbar (m + n) 2).table x = if x 0 = x 1 then 1 else 0 := by
        change (if ∀ i j : Fin 2, x i = x j then (1 : Qbar) else 0) = _
        by_cases he : x 0 = x 1
        · exact (ite_eq_left (h.mpr he)).trans (ite_eq_left he).symm
        · exact (ite_eq_right (fun hp => he (h.mp hp))).trans (ite_eq_right he).symm
      change _ = (equality Qbar (m + n) 2).table x *
        ∏ i : Fin 2, (![f, r] : Fin 2 → Fin (m + n) → Qbar) i (x i)
      rw [heq]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      by_cases same : x 0 = x 1 <;> by_cases allowed : selectorBlock m n nested j (x 0) = true <;>
        simp [selectorPairEntry, f, same, allowed]
    _ = _ := by simpa only [f, ite_mul, zero_mul] using evaluate

private theorem selectorTerm_contraction (nested : Bool) (letters : Fin 8 → Fin (m + n) → Qbar) :
    (∑ x : Fin 8 → Fin (m + n),
      (∏ j, selectorPairEntry nested j (x (selectorPorts nested (j, 0))) (x (selectorPorts nested (j, 1)))) *
      ∏ i, letters i (x i)) =
    ∏ j : Fin 4, ∑ y : Fin (m + n), if selectorBlock m n nested j y then
      letters (selectorPorts nested (j, 0)) y * letters (selectorPorts nested (j, 1)) y else 0 := by
  let e := selectorPorts nested
  let each (j : Fin 4) (x : Fin 2 → Fin (m + n)) := selectorPairEntry nested j (x 0) (x 1) *
    (letters (e (j, 0)) (x 0) * letters (e (j, 1)) (x 1))
  let reindex : (Fin 4 → Fin 2 → Fin (m + n)) ≃ (Fin 8 → Fin (m + n)) :=
    { toFun := fun x i => x (e.symm i).1 (e.symm i).2
      invFun := fun x j k => x (e (j, k))
      left_inv := by intro x; funext j k; simp
      right_inv := by intro x; funext i; simp }
  calc
    _ = ∑ x : Fin 4 → Fin 2 → Fin (m + n),
      (∏ j, selectorPairEntry nested j (reindex x (e (j, 0))) (reindex x (e (j, 1)))) *
      ∏ i, letters i (reindex x i) := (Equiv.sum_comp reindex _).symm
    _ = ∑ x : Fin 4 → Fin 2 → Fin (m + n), ∏ j, each j (x j) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Equiv.prod_comp e (fun i => letters i (reindex x i)), Fintype.prod_prod_type,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [Fin.prod_univ_two, each, reindex]
    _ = ∏ j : Fin 4, ∑ x, each j x := (Fintype.prod_sum each).symm
    _ = _ := Finset.prod_congr rfl fun j _ => selectorPairEntry_eval nested j _ _

/-- Each multilinear selector value is a sum of two products of four binary pairings. -/
theorem selector_onLetters (letters : Fin 8 → Fin (m + n) → Qbar) :
    (selector m n).onLetters letters =
      (∏ j : Fin 4, ∑ y : Fin (m + n), if selectorBlock m n true j y then
        letters (selectorPorts true (j, 0)) y * letters (selectorPorts true (j, 1)) y else 0) +
      ∏ j : Fin 4, ∑ y : Fin (m + n), if selectorBlock m n false j y then
        letters (selectorPorts false (j, 0)) y * letters (selectorPorts false (j, 1)) y else 0 := by
  change (∑ x : Fin 8 → Fin (m + n), (selector m n).table x * ∏ i : Fin 8, letters i (x i)) = _
  simp_rw [selector_table_eq_pairings, add_mul, Finset.sum_add_distrib,
    selectorTerm_contraction]

@[simp] theorem selectorPorts_nested_left (j : Fin 4) : selectorPorts true (j, 0) = ![0, 1, 4, 6] j := by
  fin_cases j <;> decide

@[simp] theorem selectorPorts_nested_right (j : Fin 4) : selectorPorts true (j, 1) = ![3, 2, 5, 7] j := by
  fin_cases j <;> decide

@[simp] theorem selectorPorts_adjacent_left (j : Fin 4) : selectorPorts false (j, 0) = ![0, 2, 4, 6] j := by
  fin_cases j <;> decide

@[simp] theorem selectorPorts_adjacent_right (j : Fin 4) : selectorPorts false (j, 1) = ![1, 3, 5, 7] j := by
  fin_cases j <;> decide

private theorem left_block_five (x : Fin 5) : ((blockNumber 2 3).symm x).isLeft = decide (x.val < 2) := by
  fin_cases x <;> decide

private theorem selector_joined_table (a : Fin 4 → Fin 5) (x y : Fin 5) :
    (selector 2 3).table (Fin.append a ![x, x, y, y]) =
      (if x.val < 2 ∧ 2 ≤ y.val then (if a 0 = a 3 ∧ a 1 = a 2 then 1 else 0) else 0) +
      (if 2 ≤ x.val ∧ y.val < 2 then (if a 0 = a 1 ∧ a 2 = a 3 then 1 else 0) else 0) := by
  have appended : Fin.append a ![x, x, y, y] = ![a 0, a 1, a 2, a 3, x, x, y, y] := by
    funext i
    fin_cases i <;> rfl
  have hleft : selectorTerm (m := 2) (n := 3) true (Fin.append a ![x, x, y, y]) =
      decide ((a 0 = a 3 ∧ a 1 = a 2) ∧ (x.val < 2 ∧ 2 ≤ y.val)) := by
    rw [appended]
    unfold selectorTerm
    congr 1
    simp [Fin.forall_fin_succ, selectorBlock, left_block_five]
    tauto
  have hright : selectorTerm (m := 2) (n := 3) false (Fin.append a ![x, x, y, y]) =
      decide ((a 0 = a 1 ∧ a 2 = a 3) ∧ (2 ≤ x.val ∧ y.val < 2)) := by
    rw [appended]
    unfold selectorTerm
    congr 1
    simp [Fin.forall_fin_succ, selectorBlock, left_block_five]
    tauto
  rw [selector_table_eq_pairings, ← selectorTerm_eq_prod, ← selectorTerm_eq_prod, hleft, hright]
  have hxlt : x.val < 2 ↔ ¬ 2 ≤ x.val := Nat.not_le.symm
  have hylt : y.val < 2 ↔ ¬ 2 ≤ y.val := Nat.not_le.symm
  by_cases hx : 2 ≤ x.val <;> by_cases hy : 2 ≤ y.val <;> simp [hxlt, hylt, hx, hy]

/-- Joining the two selecting pairs contributes a factor of `2 * 3` to each term. -/
theorem selector_joined_pairs (a : Fin 4 → Fin 5) :
    (∑ x : Fin 5, ∑ y : Fin 5, (selector 2 3).table (Fin.append a ![x, x, y, y])) =
      6 * (loopPayload 5).table a := by
  simp only [selector_joined_table, loopPayload]
  norm_num [Fin.sum_univ_succ]
  split_ifs <;> norm_num

end Undec.Fourier
