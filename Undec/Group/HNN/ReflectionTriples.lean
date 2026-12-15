module

public import Undec.Group.HNN.RegularCoordinate
public import Undec.Group.HNN.SquareCoxeter
public import Mathlib.GroupTheory.Perm.Sign

/-! Six coordinates carrying both orientations of the cyclic triples. -/

@[expose] public section

namespace Undec.ReflectionTriples

open Subgroup
open FiniteCoordinate (range_fin_three point)
open RegularCoordinate (Ambient shift)

abbrev D := Equiv.Perm (Fin 3)

/-- Rotation of the three generator indices. -/
def rotation : D := Equiv.addRight 1

/-- Reflection of the three generator indices, fixing zero. -/
def reflection : D := Equiv.swap 1 2

theorem rotation_cube : rotation ^ 3 = 1 := by
  ext i
  fin_cases i <;> decide

theorem reflection_inv : reflection⁻¹ = reflection := by
  ext i
  fin_cases i <;> decide

theorem reflection_rotation : reflection * rotation * reflection⁻¹ = rotation⁻¹ := by
  ext i
  fin_cases i <;> decide

theorem rotation_pow_zero (i : Fin 3) : (rotation ^ i.val) 0 = i := by
  fin_cases i <;> decide

/-- The orientation sign as a real weight for the coordinate count. -/
noncomputable def orientation (i : D) : ℝ := ((Equiv.Perm.sign i : ℤˣ) : ℤ)

theorem orientation_abs (i : D) : |orientation i| ≤ 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign i) with h | h <;> simp [orientation, h]

@[simp] theorem orientation_one : orientation 1 = 1 := by simp [orientation]

theorem orientation_mul (i j : D) : orientation (i * j) = orientation i * orientation j := by
  simp [orientation]

theorem sign_rotation : Equiv.Perm.sign rotation = 1 := by
  have h : rotation = Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 := by
    ext i
    fin_cases i <;> decide
  rw [h, map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide), neg_mul_neg,
    one_mul]

theorem sign_reflection : Equiv.Perm.sign reflection = -1 :=
  Equiv.Perm.sign_swap (by decide)

theorem orientation_of_sign_one {i : D} (h : Equiv.Perm.sign i = 1) : orientation i = 1 := by
  simp [orientation, h]

theorem orientation_reflection : orientation reflection = -1 := by
  simp [orientation, sign_reflection]

variable {G : Type*} [Group G] (t : Fin 3 → G)

/-- A simultaneous tuple in each ordering of the original generators. -/
def tuple (j : Fin 3) (i : D) : G := t (i j)

private theorem tuple_square (ht : ∀ j, t j ^ 2 = 1) (j : Fin 3) :
    tuple t j ^ 2 = (1 : D → G) := funext fun i => ht (i j)

private theorem tuple_project_surjective (hgen : closure {t 0, t 1, t 2} = ⊤) :
    Function.Surjective (FiniteCoordinate.project (tuple t) 1) :=
  FiniteCoordinate.project_surjective _ _ (by
    change closure (Set.range t) = ⊤
    rw [range_fin_three, hgen])

private theorem pow_mem_projectedKernel (i : D) (j k : Fin 3) (e : ℕ)
    (hi : (t (i j) * t (i k)) ^ e = 1) :
    (t j * t k) ^ e ∈ FiniteCoordinate.projectedKernel (tuple t) 1 i := by
  apply FiniteCoordinate.mem_projectedKernel_of_mem (tuple t) 1 i
    ((FiniteCoordinate.generated (tuple t)).pow_mem
      ((FiniteCoordinate.generated (tuple t)).mul_mem
        (FiniteCoordinate.generator_mem _ j) (FiniteCoordinate.generator_mem _ k)) e)
  exact hi

private theorem fixing_zero_is_reflection {i : D} (hi : i ≠ 1) (h₀ : i 0 = 0) : i = reflection := by
  have hn₁ : i 1 ≠ 0 := by
    rw [← h₀]
    exact i.injective.ne (by decide)
  have hn₂ : i 2 ≠ 0 := by
    rw [← h₀]
    exact i.injective.ne (by decide)
  have hne : i 1 ≠ i 2 := i.injective.ne (by decide)
  have h₁ : i 1 = 2 := by
    by_contra hn
    have ha : i 1 = 1 := by omega
    have hb : i 2 = 2 := by rw [ha] at hne; omega
    apply hi
    ext j
    fin_cases j
    · exact congrArg Fin.val h₀
    · exact congrArg Fin.val ha
    · exact congrArg Fin.val hb
  have h₂ : i 2 = 1 := by rw [h₁] at hne; omega
  ext j
  fin_cases j
  · exact congrArg Fin.val h₀
  · exact congrArg Fin.val h₁
  · exact congrArg Fin.val h₂

private theorem commuting_at_nonzero_first (i : D) (h₀ : i 0 ≠ 0)
    (h₁₂ : (t 1 * t 2) ^ 2 = 1) (h₂₁ : (t 2 * t 1) ^ 2 = 1) :
    ∃ j ≠ 0, (t (i 0) * t (i j)) ^ 2 = 1 := by
  have h : i 0 = 1 ∨ i 0 = 2 := by omega
  rcases h with h | h
  · refine ⟨i.symm 2, fun he => ?_, ?_⟩
    · exact (by decide : (2 : Fin 3) ≠ 1) ((i.apply_symm_apply 2).symm.trans
        ((congrArg i he).trans h))
    · rw [h, i.apply_symm_apply]
      exact h₁₂
  · refine ⟨i.symm 1, fun he => ?_, ?_⟩
    · exact (by decide : (1 : Fin 3) ≠ 2) ((i.apply_symm_apply 1).symm.trans
        ((congrArg i he).trans h))
    · rw [h, i.apply_symm_apply]
      exact h₂₁

private theorem perfect_le_projectedKernel (P : Subgroup G) [Group.IsPerfect P]
    (hgen : closure {t 0, t 1, t 2} = ⊤) (ht : ∀ j, t j ^ 2 = 1)
    (h₁₂ : (t 1 * t 2) ^ 2 = 1) (h₀₂ : (t 0 * t 2) ^ 4 = 1)
    (i : D) (hi : i ≠ 1) : P ≤ FiniteCoordinate.projectedKernel (tuple t) 1 i := by
  let N := FiniteCoordinate.projectedKernel (tuple t) 1 i
  let : N.Normal := FiniteCoordinate.projectedKernel_normal _ 1 i (tuple_project_surjective t hgen)
  have hc := CoordinateLift.commute_of_sq_mul_eq_one (ht 1) (ht 2) h₁₂
  by_cases h₀ : i 0 = 0
  · have h := fixing_zero_is_reflection hi h₀
    apply CoordinateLift.perfect_le_of_four P N (t 0) (t 1) (t 2) hgen (ht 0) (ht 1) (ht 2) hc h₀₂
    apply pow_mem_projectedKernel t i 0 1 4
    rw [h]
    exact h₀₂
  · obtain ⟨j, hj, hpow⟩ := commuting_at_nonzero_first t i h₀ h₁₂ (hc.eq ▸ h₁₂)
    fin_cases j
    · exact (hj rfl).elim
    · have hgen' : closure {t 0, t 2, t 1} = ⊤ := by
        simpa only [Set.pair_comm (t 2) (t 1)] using hgen
      exact CoordinateLift.perfect_le_of_square P N (t 0) (t 2) (t 1) hgen'
        (ht 0) (ht 2) (ht 1) hc (pow_mem_projectedKernel t i 0 1 2 hpow)
    · exact CoordinateLift.perfect_le_of_square P N (t 0) (t 1) (t 2) hgen
        (ht 0) (ht 1) (ht 2) hc.symm (pow_mem_projectedKernel t i 0 2 2 hpow)

/-- A perfect subgroup of the period-four carrier lifts to just one
of the six coordinate orderings. -/
theorem exists_word_point (P : Subgroup G) [Group.IsPerfect P]
    (hgen : closure {t 0, t 1, t 2} = ⊤) (ht : ∀ j, t j ^ 2 = 1)
    (h₁₂ : (t 1 * t 2) ^ 2 = 1) (h₀₂ : (t 0 * t 2) ^ 4 = 1) (g : P) :
    ∃ w : List (Fin 3), (w.map (tuple t)).prod = point (1 : D) g.val :=
  FiniteCoordinate.exists_word (tuple t) (tuple_square t ht)
    (FiniteCoordinate.point_mem (tuple t) 1 (tuple_project_surjective t hgen)
      P (perfect_le_projectedKernel t P hgen ht h₁₂ h₀₂) g)

/-- The marked involution and the order-three cycler. -/
def letters : Fin 2 → Ambient D G :=
  ![SemidirectProduct.inl (tuple t 0), SemidirectProduct.inr rotation]

theorem letters_zero_square (ht : ∀ j, t j ^ 2 = 1) : letters t 0 ^ 2 = 1 := by
  change (SemidirectProduct.inl (tuple t 0) : Ambient D G) ^ 2 = 1
  rw [← map_pow, tuple_square t ht, map_one]

theorem letters_one_cube : letters t 1 ^ 3 = 1 := by
  change (SemidirectProduct.inr rotation : Ambient D G) ^ 3 = 1
  rw [← map_pow, rotation_cube, map_one]

theorem letters_one_pow_conj (i : Fin 3) :
    letters t 1 ^ i.val * letters t 0 * (letters t 1 ^ i.val)⁻¹ =
      SemidirectProduct.inl (tuple t i) := by
  change (SemidirectProduct.inr rotation : Ambient D G) ^ i.val *
      SemidirectProduct.inl (tuple t 0) * ((SemidirectProduct.inr rotation : Ambient D G) ^ i.val)⁻¹ = _
  simp only [← map_pow, RegularCoordinate.inr_conj_inl]
  congr 1
  funext j
  change t (j ((rotation ^ i.val) 0)) = t (j i)
  rw [rotation_pow_zero]

/-- Reflection is conjugation by the opposite orientation in the regular ambient group. -/
def mirror (G : Type*) [Group G] : MulAut (Ambient D G) :=
  MulAut.conj (SemidirectProduct.inr reflection)

@[simp] theorem mirror_zero : mirror G (letters t 0) = letters t 0 := by
  change (SemidirectProduct.inr reflection : Ambient D G) * SemidirectProduct.inl (tuple t 0) *
    (SemidirectProduct.inr reflection)⁻¹ = _
  rw [RegularCoordinate.inr_conj_inl]
  rfl

@[simp] theorem mirror_one : mirror G (letters t 1) = (letters t 1)⁻¹ := by
  change (SemidirectProduct.inr reflection : Ambient D G) * SemidirectProduct.inr rotation *
    (SemidirectProduct.inr reflection)⁻¹ = (SemidirectProduct.inr rotation)⁻¹
  rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, reflection_rotation]

/-- The finite orientation character on the ambient group. -/
noncomputable def signHom (G : Type*) [Group G] : Ambient D G →* ℤˣ :=
  Equiv.Perm.sign.comp SemidirectProduct.rightHom

@[simp] theorem signHom_letters (i : Fin 2) : signHom G (letters t i) = 1 := by
  fin_cases i
  · change Equiv.Perm.sign (1 : D) = 1
    exact map_one _
  · exact sign_rotation

end Undec.ReflectionTriples
