module

public import Undec.Group.HNN.ReflectedThreeAlphabet
public import Undec.Network.FourierSelector

/-! The two isotropic letters and the binary pairings of the reflected Holant family. -/

@[expose] public section

namespace Undec.Reflection.Three

open ReflectedHNN (threeDual)
open scoped BigOperators

/-- The isotropic pair and the remaining coordinate vector. -/
def letter {K : Type} [Ring K] (i : K) : Fin 3 → Fin 3 → K :=
  ![![1, i, 0], ![1, -i, 0], ![0, 0, 1]]

private theorem independent (i : Qbar) (sq : i ^ 2 = -1) : LinearIndependent Qbar (letter i) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  have h₀ := congrFun hc (0 : Fin 3)
  have h₁ := congrFun hc (1 : Fin 3)
  have h₂ := congrFun hc (2 : Fin 3)
  simp [Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, letter] at h₀ h₁ h₂
  have hi : i ≠ 0 := fun h => by simp [h] at sq
  have hd : c 0 - c 1 = 0 := (mul_eq_zero.mp (show i * (c 0 - c 1) = 0 by
    linear_combination h₁)).resolve_left hi
  have hz₀ : c 0 = 0 := by linear_combination (h₀ + hd) / 2
  have hz₁ : c 1 = 0 := by linear_combination (h₀ - hd) / 2
  fin_cases j
  · exact hz₀
  · exact hz₁
  · exact h₂

/-- The reflected three-value lettering with the specified group degrees. -/
noncomputable def lettering {Γ : Type} (i : Qbar) (sq : i ^ 2 = -1) (deg : Fin 3 → Γ) :
    Lettering 3 Γ where
  letter := letter i
  independent := by exact independent i sq
  deg := deg

private noncomputable def dualVector (i : Qbar) : Fin 3 → Fin 3 → Qbar :=
  ![![1 / 2, -i / 2, 0], ![1 / 2, i / 2, 0], ![0, 0, 1]]

private theorem dualLetter_eq_vector {Γ : Type} (i : Qbar) (sq : i ^ 2 = -1)
    (deg : Fin 3 → Γ) (a : Fin 3) : (lettering i sq deg).dualLetter a = dualVector i a := by
  apply Lettering.dualLetter_eq
  intro b
  change (∑ x : Fin 3, dualVector i a x * letter i b x) = _
  fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_three, dualVector, letter] <;>
    ring_nf <;> rw [sq] <;> norm_num

/-- The three possible weights of a structural binary equality. -/
def pairWeight {K : Type} [Semiring K] (a b : Fin 3) : K :=
  if b = threeDual a then if a = 2 then 1 else 2 else 0

theorem equality_value {Γ : Type} (i : Qbar) (sq : i ^ 2 = -1)
    (deg : Fin 3 → Γ) (a b : Fin 3) :
    (equality Qbar 3 2).onLetters ![(lettering i sq deg).letter a, (lettering i sq deg).letter b] =
      pairWeight a b := by
  rw [Lettering.equality_onLetters (by decide : 0 < 2)]
  change (∑ x : Fin 3, ∏ j : Fin 2, (![letter i a, letter i b] : Fin 2 → Fin 3 → Qbar) j x) = _
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_three, letter, pairWeight, threeDual] <;>
    ring_nf <;> rw [sq] <;> norm_num

theorem equality_dual_ne_zero {Γ : Type} (i : Qbar) (sq : i ^ 2 = -1)
    (deg : Fin 3 → Γ) (a : Fin 3) :
    (equality Qbar 3 2).onLetters ![(lettering i sq deg).letter a, (lettering i sq deg).letter (threeDual a)] ≠ 0 := by
  rw [equality_value]
  by_cases h : a = 2 <;> simp [pairWeight, h]

theorem equality_readsTrivially {Γ : Type} [Group Γ] (i : Qbar) (sq : i ^ 2 = -1)
    (deg : Fin 3 → Γ) (dual : ∀ a, deg (threeDual a) = (deg a)⁻¹) :
    (lettering i sq deg).ReadsTrivially (equality Qbar 3 2) := by
  intro a support
  change Fin 2 → Fin 3 at a
  have e : (fun j => (lettering i sq deg).letter (a j)) =
      ![(lettering i sq deg).letter (a 0), (lettering i sq deg).letter (a 1)] := by
    funext j
    fin_cases j <;> rfl
  have paired : a 1 = threeDual (a 0) := by
    by_contra h
    have hpair := (congrArg (equality Qbar 3 2).onLetters e).trans (equality_value i sq deg (a 0) (a 1))
    exact support (hpair.trans (ite_eq_right h))
  change (deg (a 0))⁻¹ * ((deg (a 1))⁻¹ * 1) = 1
  rw [paired, dual, inv_inv, mul_one, inv_mul_cancel]

private theorem selectorBlock_same (nested : Bool) (j : Fin 4) :
    Fourier.selectorBlock 2 1 nested j (0 : Fin 3) = Fourier.selectorBlock 2 1 nested j (1 : Fin 3) := by
  cases nested <;> fin_cases j <;> decide

private theorem restrictedDual_zero {Γ : Type} (i : Qbar) (sq : i ^ 2 = -1) (deg : Fin 3 → Γ)
    (nested : Bool) (j : Fin 4) (a b : Fin 3) (hne : b ≠ threeDual a) :
    (∑ x : Fin 3, if Fourier.selectorBlock 2 1 nested j x then
      (lettering i sq deg).dualLetter a x * (lettering i sq deg).dualLetter b x else 0) = 0 := by
  rw [dualLetter_eq_vector, dualLetter_eq_vector, Fin.sum_univ_three, ← selectorBlock_same]
  have h01 : dualVector i a 0 * dualVector i b 0 + dualVector i a 1 * dualVector i b 1 = 0 := by
    fin_cases a <;> fin_cases b <;> norm_num [threeDual] at hne <;>
      norm_num [dualVector] <;> ring_nf <;> rw [sq] <;> norm_num
  have h2 : dualVector i a 2 * dualVector i b 2 = 0 := by
    fin_cases a <;> fin_cases b <;> norm_num [threeDual] at hne <;> norm_num [dualVector]
  by_cases first : Fourier.selectorBlock 2 1 nested j (0 : Fin 3) <;>
    by_cases last : Fourier.selectorBlock 2 1 nested j (2 : Fin 3) <;>
    simp [first, last, h01, h2]

private theorem reading_of_paired {Γ : Type} [Group Γ] (L : Lettering 3 Γ)
    (nested : Bool) (a : Fin 8 → Fin 3)
    (paired : ∀ j, L.deg (a (Fourier.selectorPorts nested (j, 1))) =
      (L.deg (a (Fourier.selectorPorts nested (j, 0))))⁻¹) : L.constraintReading a = 1 := by
  have h₀ := paired 0
  have h₁ := paired 1
  have h₂ := paired 2
  have h₃ := paired 3
  cases nested <;> {
    simp at h₀ h₁ h₂ h₃
    change L.deg (a 0) * (L.deg (a 1) * (L.deg (a 2) * (L.deg (a 3) *
      (L.deg (a 4) * (L.deg (a 5) * (L.deg (a 6) * (L.deg (a 7) * 1))))))) = 1
    simp [h₀, h₁, h₂, h₃] }

/-- Both selector terms pair dual letters and read the identity. -/
theorem selector_readsTrivially {Γ : Type} [Group Γ] (i : Qbar) (sq : i ^ 2 = -1)
    (deg : Fin 3 → Γ) (dual : ∀ a, deg (threeDual a) = (deg a)⁻¹) :
    (lettering i sq deg).ConstraintReadsTrivially (Fourier.selector 2 1) := by
  intro a support
  let L := lettering i sq deg
  let factor (nested : Bool) (j : Fin 4) := ∑ x : Fin 3, if Fourier.selectorBlock 2 1 nested j x then
    L.dualLetter (a (Fourier.selectorPorts nested (j, 0))) x *
    L.dualLetter (a (Fourier.selectorPorts nested (j, 1))) x else 0
  have hcoef : L.coefficient (Fourier.selector 2 1) a =
      (∏ j, factor true j) + ∏ j, factor false j := Fourier.selector_onLetters _
  have nonzeroTerm : ∃ b : Bool, (∏ j, factor b j) ≠ 0 := by
    by_cases h : (∏ j, factor true j) = 0
    · exact ⟨false, fun hf => support (by rw [hcoef, h, hf, add_zero])⟩
    · exact ⟨true, h⟩
  obtain ⟨b, hb⟩ := nonzeroTerm
  apply reading_of_paired L b
  intro j
  let u := a (Fourier.selectorPorts b (j, 0))
  let v := a (Fourier.selectorPorts b (j, 1))
  have paired : v = threeDual u := by
    by_contra h
    exact hb (Finset.prod_eq_zero (Finset.mem_univ j) (restrictedDual_zero i sq deg b j u v h))
  change deg v = (deg u)⁻¹
  rw [paired, dual]

end Undec.Reflection.Three
