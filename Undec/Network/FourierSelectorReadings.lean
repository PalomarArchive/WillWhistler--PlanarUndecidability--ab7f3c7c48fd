module

public import Undec.Network.FourierSelector

/-! Degree readings of the full selector, including the two restricted Fourier pairings. -/

@[expose] public section

namespace Undec.Fourier

variable {m n : ℕ} [NeZero m] [NeZero n] {Γ : Type} [Group Γ]
variable (r s : Qbar) (hr : IsPrimitiveRoot r m) (hs : IsPrimitiveRoot s n)
variable (first : Multiplicative (ZMod m) →* Γ) (second : Multiplicative (ZMod n) →* Γ)

local notation "L" => lettering r s hr hs first second
local notation "e" => blockNumber m n

/-- In the unscaled lettering the coordinate dual is the inverse character divided by the block size. -/
theorem dualLetter_eq_block (a : Blocks m n) :
    (L).dualLetter (e a) = fun x => (blockSize a : Qbar)⁻¹ * blockLetter r s (dual a) ((e).symm x) := by
  apply (L).dualLetter_eq
  intro j
  have pairing : (∑ x : Fin (m + n), blockLetter r s (dual a) ((e).symm x) * (L).letter j x) =
      if (e).symm j = a then (blockSize a : Qbar) else 0 := by
    change (∑ x : Fin (m + n), blockLetter r s (dual a) ((e).symm x) *
      blockLetter r s ((e).symm j) ((e).symm x)) = _
    calc
      _ = ∑ x : Blocks m n, blockLetter r s (dual a) x * blockLetter r s ((e).symm j) x :=
        Equiv.sum_comp (e).symm _
      _ = _ := by
        rw [blockLetter_pairing r s hr hs, dual_involutive a]
        cases a <;> rfl
  simp_rw [mul_assoc, ← Finset.mul_sum, pairing]
  have hn : (blockSize a : Qbar) ≠ 0 := Nat.cast_ne_zero.mpr (blockSize_pos a).ne'
  by_cases h : j = e a
  · simp [h, inv_mul_cancel₀ hn]
  · have hne : (e).symm j ≠ a := fun h' => h ((e).symm_apply_eq.mp h')
    simp [h, hne]

@[simp] theorem degree_dual_block (a : Blocks m n) :
    (L).deg (e (dual a)) = ((L).deg (e a))⁻¹ := by
  cases a <;> simp [lettering, dual, ← map_inv]

private theorem sum_bool_indicator {A : Type*} [Fintype A] (p : Bool) (f : A → Qbar) :
    (∑ x, if p then f x else 0) = if p then ∑ x, f x else 0 := by
  cases p <;> simp

private theorem selectorBlock_on_left (nested : Bool) (j : Fin 4) (x : ZMod m) :
    selectorBlock m n nested j (e (.inl x)) = if j = 2 then nested else if j = 3 then !nested else true := by
  cases nested <;> simp [selectorBlock]

private theorem selectorBlock_on_right (nested : Bool) (j : Fin 4) (x : ZMod n) :
    selectorBlock m n nested j (e (.inr x)) = if j = 2 then !nested else if j = 3 then nested else true := by
  cases nested <;> simp [selectorBlock]

include hr hs in
private theorem restrictedPair_zero (nested : Bool) (j : Fin 4) (u v : Blocks m n) (hne : v ≠ dual u) :
    (∑ x : Fin (m + n), if selectorBlock m n nested j x then
      blockLetter r s u ((e).symm x) * blockLetter r s v ((e).symm x) else 0) = 0 := by
  rw [← Equiv.sum_comp e (fun x => if selectorBlock m n nested j x then
    blockLetter r s u ((e).symm x) * blockLetter r s v ((e).symm x) else 0), Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply, selectorBlock_on_left, selectorBlock_on_right]
  cases u with
  | inl a =>
    cases v with
    | inl b =>
      have hab : a + b ≠ 0 := by
        rw [add_comm]
        simpa [dual, ne_eq, add_eq_zero_iff_eq_neg] using hne
      simp only [blockLetter, mul_zero, ite_self, Finset.sum_const_zero, add_zero]
      rw [sum_bool_indicator, cyclic_orthogonality r hr, ite_eq_right hab, ite_self]
    | inr b => simp [blockLetter]
  | inr a =>
    cases v with
    | inl b => simp [blockLetter]
    | inr b =>
      have hab : a + b ≠ 0 := by
        rw [add_comm]
        simpa [dual, ne_eq, add_eq_zero_iff_eq_neg] using hne
      simp only [blockLetter, mul_zero, ite_self, Finset.sum_const_zero, zero_add]
      rw [sum_bool_indicator, cyclic_orthogonality s hs, ite_eq_right hab, ite_self]

private theorem restrictedDualPair_zero (nested : Bool) (j : Fin 4) (u v : Fin (m + n))
    (hne : (e).symm v ≠ dual ((e).symm u)) :
    (∑ x : Fin (m + n), if selectorBlock m n nested j x then
      (L).dualLetter u x * (L).dualLetter v x else 0) = 0 := by
  let a := (e).symm u
  let b := (e).symm v
  have hdu : (L).dualLetter u = fun x => (blockSize a : Qbar)⁻¹ * blockLetter r s (dual a) ((e).symm x) := by
    simpa only [a, Equiv.apply_symm_apply] using dualLetter_eq_block r s hr hs first second a
  have hdv : (L).dualLetter v = fun x => (blockSize b : Qbar)⁻¹ * blockLetter r s (dual b) ((e).symm x) := by
    simpa only [b, Equiv.apply_symm_apply] using dualLetter_eq_block r s hr hs first second b
  have hne' : dual b ≠ dual (dual a) := fun h => hne (dual_involutive.injective h)
  rw [hdu, hdv]
  let c := (blockSize a : Qbar)⁻¹ * (blockSize b : Qbar)⁻¹
  have h := restrictedPair_zero r s hr hs nested j (dual a) (dual b) hne'
  calc
    _ = c * ∑ x : Fin (m + n), if selectorBlock m n nested j x then
        blockLetter r s (dual a) ((e).symm x) * blockLetter r s (dual b) ((e).symm x) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : selectorBlock m n nested j x <;> simp [c, hx, mul_assoc, mul_left_comm]
    _ = 0 := by rw [h, mul_zero]

omit [NeZero m] [NeZero n] in
private theorem readings_of_paired {L₀ : Lettering (m + n) Γ} (nested : Bool)
    (a : Fin 8 → Fin (m + n))
    (paired : ∀ j, L₀.deg (a (selectorPorts nested (j, 1))) =
      (L₀.deg (a (selectorPorts nested (j, 0))))⁻¹) :
    L₀.constraintReading a = 1 ∧ L₀.constraintReading (a ∘ Fin.rev) = 1 := by
  have h₀ := paired 0
  have h₁ := paired 1
  have h₂ := paired 2
  have h₃ := paired 3
  cases nested <;> {
    simp at h₀ h₁ h₂ h₃
    constructor
    · change L₀.deg (a 0) * (L₀.deg (a 1) * (L₀.deg (a 2) * (L₀.deg (a 3) *
        (L₀.deg (a 4) * (L₀.deg (a 5) * (L₀.deg (a 6) * (L₀.deg (a 7) * 1))))))) = 1
      simp [h₀, h₁, h₂, h₃]
    · change L₀.deg (a 7) * (L₀.deg (a 6) * (L₀.deg (a 5) * (L₀.deg (a 4) *
        (L₀.deg (a 3) * (L₀.deg (a 2) * (L₀.deg (a 1) * (L₀.deg (a 0) * 1))))))) = 1
      simp [h₀, h₁, h₂, h₃] }

/-- Both orders of a supported Fourier coordinate of the selector read the identity. -/
theorem selector_readings (a : Fin 8 → Fin (m + n)) (hn : (L).coefficient (selector m n) a ≠ 0) :
    (L).constraintReading a = 1 ∧ (L).constraintReading (a ∘ Fin.rev) = 1 := by
  let factor (nested : Bool) (j : Fin 4) := ∑ x : Fin (m + n),
    if selectorBlock m n nested j x then (L).dualLetter (a (selectorPorts nested (j, 0))) x *
      (L).dualLetter (a (selectorPorts nested (j, 1))) x else 0
  have hcoef : (L).coefficient (selector m n) a = (∏ j, factor true j) + ∏ j, factor false j :=
    selector_onLetters _
  have existsTerm : ∃ b : Bool, (∏ j, factor b j) ≠ 0 := by
    by_cases h : (∏ j, factor true j) = 0
    · refine ⟨false, fun hf => hn ?_⟩
      rw [hcoef, h, hf, add_zero]
    · exact ⟨true, h⟩
  obtain ⟨b, hb⟩ := existsTerm
  apply readings_of_paired b
  intro j
  let u := a (selectorPorts b (j, 0))
  let v := a (selectorPorts b (j, 1))
  have hdual : (e).symm v = dual ((e).symm u) := by
    by_contra h
    have hzero : factor b j = 0 := restrictedDualPair_zero r s hr hs first second b j u v h
    exact hb (Finset.prod_eq_zero (Finset.mem_univ j) hzero)
  simpa only [Equiv.apply_symm_apply, ← hdual] using degree_dual_block r s hr hs first second ((e).symm u)

/-- The selector reads the identity in every supported Fourier coordinate. -/
theorem selector_reads_trivially : (L).ConstraintReadsTrivially (selector m n) :=
  fun a ha => (selector_readings r s hr hs first second a ha).1

end Undec.Fourier
