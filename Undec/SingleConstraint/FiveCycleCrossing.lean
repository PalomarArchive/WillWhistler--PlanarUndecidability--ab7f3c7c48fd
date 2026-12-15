module

public import Undec.SingleConstraint.FiveCycleVanishing

/-! The value of a single five-cycle tensor with its two copies of each
unary function identified. -/

@[expose] public section

namespace Undec.SingleConstraint

open scoped BigOperators

local notation "matchingRow" => (fun i : Fin 5 => Row.mk 0 [Fin.castAdd 5 i, Fin.natAdd 5 i])

/-- Identify port `i` with port `i + 5` at one copy of the tensor. -/
abbrev fiveCycleCrossingCode : Code :=
  ⟨10, [⟨0, List.ofFn id⟩], List.ofFn matchingRow, []⟩

@[simp] theorem fiveCycleCrossingCode_edgeCount : fiveCycleCrossingCode.edgeCount = 10 := rfl

@[simp] theorem fiveCycleCrossingCode_closed : fiveCycleCrossingCode.legs = [] := rfl

theorem fiveCycleCrossingCode_wellFormed :
    fiveCycleCrossingCode.WellFormed (cspPalette fiveCycleTensor) := by
  refine ⟨?_, ?_, ?_⟩
  · intro row mem
    change row ∈ [⟨0, List.ofFn id⟩] at mem
    have eq := List.mem_singleton.mp mem
    subst row
    exact ⟨by decide, by rfl⟩
  · intro row mem
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
    exact Or.inr ⟨rfl, rfl, List.cons_ne_nil _ _⟩
  · intro e
    fin_cases e <;> decide

private theorem matchingRow_value (x y : Fin 5 → Fin 5) (i : Fin 5) :
    structuralValue (cspPalette fiveCycleTensor) (Fin.append x y) (matchingRow i) =
      if x i = y i then 1 else 0 := by
  have agree : (∀ a ∈ [i.castAdd 5, i.natAdd 5], ∀ b ∈ [i.castAdd 5, i.natAdd 5],
      Fin.append x y a = Fin.append x y b) ↔ x i = y i := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro equal
      simpa only [Fin.append_left, Fin.append_right] using
        equal (i.castAdd 5) (Or.inl rfl) (i.natAdd 5) (Or.inr rfl)
    · intro equal a ha b hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        simp only [Fin.append_left, Fin.append_right, equal]
  simp only [structuralValue, cspPalette, List.length_nil, and_self, ite_true,
    agree]

private theorem tensor_append_self (x : Fin 5 → Fin 5) :
    fiveCycleTensor.table (Fin.append x x) =
      ∏ i : Fin 5, cycleDifference (i.val : ZMod 5) (x i) ^ 2 := by
  rw [fiveCycleTensor_table, Fin.prod_univ_add (a := 5) (b := 5), ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have index_eq : ((i.natAdd 5).val : ZMod 5) = (i.val : ZMod 5) := by
    change (((5 + i.val : ℕ) : ZMod 5)) = _
    rw [Nat.cast_add, ZMod.natCast_self, zero_add]
  simp only [index_eq, Fin.val_castAdd, Fin.append_left, Fin.append_right, pow_two]

private theorem weight_append (x y : Fin 5 → Fin 5) :
    fiveCycleCrossingCode.weight (cspPalette fiveCycleTensor) (Fin.append x y) =
      if x = y then ∏ i : Fin 5, cycleDifference (i.val : ZMod 5) (x i) ^ 2 else 0 := by
  have left_value (a : Fin 10 → Fin 5) :
      (fiveCycleCrossingCode.left.map (rowValue (cspPalette fiveCycleTensor).left a)).prod =
        fiveCycleTensor.table a := by
    let ports : List (Fin 10) := List.ofFn id
    have len : ports.length = 10 := List.length_ofFn
    change rowValue [fiveCycleTensor] a ⟨0, ports⟩ * 1 = _
    rw [mul_one, rowValue,
      dite_eq_left (show 0 < ([fiveCycleTensor] : List (Signature Qbar 5)).length by decide)]
    change (if h : ports.length = 10 then
      fiveCycleTensor.table (fun i => a (ports.get (i.cast h.symm))) else 0) = _
    rw [dite_eq_left len]
    congr 1
    funext i
    apply congrArg a
    apply Fin.ext
    simp only [ports, List.get_eq_getElem, List.getElem_ofFn, id_eq]
    rfl
  have right_value :
      (fiveCycleCrossingCode.right.map
        (structuralValue (cspPalette fiveCycleTensor) (Fin.append x y))).prod =
        if x = y then 1 else 0 := by
    change ((List.ofFn matchingRow).map (structuralValue (cspPalette fiveCycleTensor)
      (Fin.append x y))).prod = _
    rw [List.map_ofFn, Fin.prod_ofFn]
    simp_rw [Function.comp_apply, matchingRow_value]
    by_cases same : x = y
    · simp [same]
    · have different : ∃ i, x i ≠ y i := by simpa only [funext_iff, not_forall] using same
      obtain ⟨i, hi⟩ := different
      rw [ite_eq_right same]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  rw [Code.weight, left_value, right_value]
  by_cases same : x = y
  · subst y
    simp [tensor_append_self]
  · simp [same]

/-- The crossing closure has value `2^5 = 32`. -/
theorem fiveCycleCrossingCode_value :
    holant (cspPalette fiveCycleTensor) fiveCycleCrossingCode = 32 := by
  classical
  unfold holant
  change (∑ a : Fin 10 → Fin 5, fiveCycleCrossingCode.weight (cspPalette fiveCycleTensor) a) = _
  rw [← Equiv.sum_comp (Fin.appendEquiv 5 5) _, Fintype.sum_prod_type]
  change (∑ x : Fin 5 → Fin 5, ∑ y : Fin 5 → Fin 5,
    fiveCycleCrossingCode.weight (cspPalette fiveCycleTensor) (Fin.append x y)) = _
  simp only [weight_append, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Fintype.prod_sum (fun (i : Fin 5) (a : Fin 5) => cycleDifference (i.val : ZMod 5) a ^ 2)]
  norm_num [cycleDifference_sq_sum]

/-- Planarity would force the value of this closure to vanish. -/
theorem fiveCycleCrossingCode_not_plane : ¬ fiveCycleCrossingCode.IsPlane := by
  intro plane
  have zero := fiveCycleTensor_vanishes (c := fiveCycleCrossingCode)
    ⟨fiveCycleCrossingCode_closed, fiveCycleCrossingCode_wellFormed, plane⟩ (by decide)
  rw [fiveCycleCrossingCode_value] at zero
  norm_num at zero

end Undec.SingleConstraint
