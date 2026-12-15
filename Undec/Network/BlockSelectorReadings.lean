module

public import Undec.Network.BlockSelector

/-! Inverse-degree pairings give trivial readings in both orders of the selector. -/

@[expose] public section

namespace Undec.Network.BlockSelector

open Undec.Fourier (selectorPorts)
open scoped BigOperators

variable {q : ℕ} {Γ : Type}

/-- The unrestricted diagonal and each restricted diagonal are supported on dual pairs. -/
structure Compatible (L : Lettering q Γ) (dual : Fin q → Fin q) (first second : Finset (Fin q)) : Prop where
  full : ∀ a b, (∑ x, L.dualLetter a x * L.dualLetter b x) ≠ 0 → b = dual a
  first : ∀ a b, (∑ x ∈ first, L.dualLetter a x * L.dualLetter b x) ≠ 0 → b = dual a
  second : ∀ a b, (∑ x ∈ second, L.dualLetter a x * L.dualLetter b x) ≠ 0 → b = dual a

theorem Compatible.support {L : Lettering q Γ} {dual : Fin q → Fin q} {first second : Finset (Fin q)}
    (h : Compatible L dual first second) (nested : Bool) (j : Fin 4) {a b : Fin q}
    (nonzero : (∑ x ∈ allowed first second nested j, L.dualLetter a x * L.dualLetter b x) ≠ 0) :
    b = dual a := by
  unfold allowed at nonzero
  split_ifs at nonzero <;> first | exact h.full a b nonzero | exact h.first a b nonzero | exact h.second a b nonzero

variable [Group Γ]

private theorem paired_readings (d : Fin 8 → Γ) (nested : Bool)
    (paired : ∀ j, d (selectorPorts nested (j, 1)) = (d (selectorPorts nested (j, 0)))⁻¹) :
    (List.ofFn d).prod = 1 ∧ (List.ofFn (d ∘ Fin.rev)).prod = 1 := by
  have h₀ := paired 0
  have h₁ := paired 1
  have h₂ := paired 2
  have h₃ := paired 3
  change (d 0 * (d 1 * (d 2 * (d 3 * (d 4 * (d 5 * (d 6 * (d 7 * 1)))))))) = 1 ∧
    (d 7 * (d 6 * (d 5 * (d 4 * (d 3 * (d 2 * (d 1 * (d 0 * 1)))))))) = 1
  cases nested <;> {
    simp at h₀ h₁ h₂ h₃
    simp [h₀, h₁, h₂, h₃] }

/-- Supported selector configurations read the identity in both cyclic senses. -/
theorem selector_readings (L : Lettering q Γ) (dual : Fin q → Fin q)
    (first second : Finset (Fin q)) (compatible : Compatible L dual first second)
    (inverseDegree : ∀ a, L.deg (dual a) = (L.deg a)⁻¹)
    (a : Fin 8 → Fin q) (nonzero : L.coefficient (selector Qbar first second) a ≠ 0) :
    L.constraintReading a = 1 ∧ L.constraintReading (a ∘ Fin.rev) = 1 := by
  let contribution (nested : Bool) (j : Fin 4) :=
    ∑ x ∈ allowed first second nested j, L.dualLetter (a (selectorPorts nested (j, 0))) x *
      L.dualLetter (a (selectorPorts nested (j, 1))) x
  have eval : L.coefficient (selector Qbar first second) a =
      (∏ j, contribution true j) + ∏ j, contribution false j := selector_onLetters first second _
  have someSmoothing : ∃ nested : Bool, (∏ j, contribution nested j) ≠ 0 := by
    by_cases h : (∏ j, contribution true j) = 0
    · exact ⟨false, fun hz => nonzero (by rw [eval, h, hz, zero_add])⟩
    · exact ⟨true, h⟩
  obtain ⟨nested, nz⟩ := someSmoothing
  refine paired_readings (L.deg ∘ a) nested fun j => ?_
  have support : contribution nested j ≠ 0 :=
    fun hz => nz (Finset.prod_eq_zero (Finset.mem_univ j) hz)
  exact (congrArg L.deg (compatible.support nested j support)).trans (inverseDegree _)

/-- The selector and its reflection read trivially. -/
theorem both_readsTrivially (L : Lettering q Γ) (dual : Fin q → Fin q)
    (first second : Finset (Fin q)) (compatible : Compatible L dual first second)
    (inverseDegree : ∀ a, L.deg (dual a) = (L.deg a)⁻¹) :
    L.ConstraintReadsTrivially (selector Qbar first second) ∧
      L.ConstraintReadsTrivially (selector Qbar first second).reflect := by
  refine ⟨fun a nz => (selector_readings L dual first second compatible inverseDegree a nz).1, ?_⟩
  intro a nz
  change Fin 8 → Fin q at a
  have support : L.coefficient (selector Qbar first second) (a ∘ Fin.rev) ≠ 0 :=
    fun hz => nz ((L.coefficient_reflect (selector Qbar first second) a).trans hz)
  have read := (selector_readings L dual first second compatible inverseDegree (a ∘ Fin.rev) support).2
  have same : (a ∘ Fin.rev) ∘ Fin.rev = a := by
    funext i
    simp [Function.comp_def]
  rw [same] at read
  exact read

end Undec.Network.BlockSelector
