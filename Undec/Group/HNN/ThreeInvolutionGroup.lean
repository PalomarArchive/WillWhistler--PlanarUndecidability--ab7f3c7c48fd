module

public import Undec.Group.HNN.SymmetricHNNGroup
public import Mathlib.GroupTheory.SemidirectProduct

/-! The three-involution semidirect product and its invariant window count. -/

@[expose] public section

namespace Undec.ThreeInvolutions

open Stems (C₂ marker marker_ne_one marker_mul_self)

noncomputable section

variable {G : Type} [Group G] {n : ℕ} (d : Data G n)

theorem flip_involutive : Function.Involutive (flip d) :=
  (reversingData d).extensionHom_involutive

def action : C₂ →* MulAut (Extension d) := TwoLetters.involutionHom (flip d) (by
  apply MulEquiv.ext
  exact flip_involutive d)

@[simp] theorem action_marker : action d marker = flip d := TwoLetters.involutionHom_marker ..

abbrev Ambient := SemidirectProduct (Extension d) C₂ (action d)

def inclusion : Extension d →* Ambient d := SemidirectProduct.inl

def reflection : Ambient d := SemidirectProduct.inr marker

@[simp] theorem reflection_mul_self : reflection d * reflection d = 1 := by
  rw [reflection, ← map_mul, marker_mul_self, map_one]

@[simp] theorem reflection_inv : (reflection d)⁻¹ = reflection d :=
  inv_eq_of_mul_eq_one_right (reflection_mul_self d)

theorem reflection_conj (x : Extension d) :
    reflection d * inclusion d x * reflection d = inclusion d (flip d x) := by
  calc
    _ = reflection d * inclusion d x * (reflection d)⁻¹ := by rw [reflection_inv]
    _ = inclusion d (action d marker x) := by
      simpa only [reflection, inclusion, map_inv] using
        (SemidirectProduct.inl_aut (φ := action d) marker x).symm
    _ = _ := by rw [action_marker]

/-- The paper's three generating involutions. -/
def letters : Fin 3 → Ambient d :=
  ![inclusion d (stable d) * reflection d, reflection d, reflection d * inclusion d (middle d)]

@[simp] theorem letters_zero : letters d 0 = inclusion d (stable d) * reflection d := rfl

@[simp] theorem letters_one : letters d 1 = reflection d := rfl

@[simp] theorem letters_two : letters d 2 = reflection d * inclusion d (middle d) := rfl

theorem letters_square (i : Fin 3) : letters d i ^ 2 = 1 := by
  rw [pow_two]
  fin_cases i
  · change (inclusion d (stable d) * reflection d) * (inclusion d (stable d) * reflection d) = 1
    calc
      _ = inclusion d (stable d) * (reflection d * inclusion d (stable d) * reflection d) := by group
      _ = _ := by rw [reflection_conj, flip_stable, ← map_mul, mul_inv_cancel, map_one]
  · simp
  · change (reflection d * inclusion d (middle d)) * (reflection d * inclusion d (middle d)) = 1
    calc
      _ = (reflection d * inclusion d (middle d) * reflection d) * inclusion d (middle d) := by group
      _ = _ := by rw [reflection_conj, flip_middle, ← map_mul, middle_mul_self, map_one]

@[simp] theorem letters_zero_mul_one : letters d 0 * letters d 1 = inclusion d (stable d) := by
  simp [mul_assoc]

@[simp] theorem letters_one_mul_two : letters d 1 * letters d 2 = inclusion d (middle d) := by
  simp [← mul_assoc]

theorem letters_one_mul_two_square : (letters d 1 * letters d 2) ^ 2 = 1 := by
  rw [letters_one_mul_two, pow_two, ← map_mul, middle_mul_self, map_one]

theorem letters_generate (hgen : Subgroup.closure (Set.range d.generator) = ⊤) :
    Subgroup.closure {letters d 0, letters d 1, letters d 2} = ⊤ := by
  let S := Subgroup.closure {letters d 0, letters d 1, letters d 2}
  have h₀ : letters d 0 ∈ S := Subgroup.subset_closure (by simp)
  have h₁ : letters d 1 ∈ S := Subgroup.subset_closure (by simp)
  have h₂ : letters d 2 ∈ S := Subgroup.subset_closure (by simp)
  have hs : stable d ∈ S.comap (inclusion d) := by
    change inclusion d (stable d) ∈ S
    rw [← letters_zero_mul_one]
    exact S.mul_mem h₀ h₁
  have hu : middle d ∈ S.comap (inclusion d) := by
    change inclusion d (middle d) ∈ S
    rw [← letters_one_mul_two]
    exact S.mul_mem h₁ h₂
  have htop := generated_by_stable_middle d hgen (S.comap (inclusion d)) hs hu
  apply (Subgroup.eq_top_iff' S).mpr
  intro x
  rw [← SemidirectProduct.inl_left_mul_inr_right x]
  apply S.mul_mem
  · exact show x.left ∈ S.comap (inclusion d) from htop.symm ▸ Subgroup.mem_top _
  · obtain hc | hc := TwoLetters.c₂_eq_one_or_marker x.right
    · simp [hc]
    · rw [hc]
      exact h₁

/-- The copy of the HNN extension, consisting of all elements with trivial reflection coordinate. -/
def even : Subgroup (Ambient d) := (inclusion d).range

theorem even_eq_ker : even d = (SemidirectProduct.rightHom (φ := action d)).ker :=
  SemidirectProduct.range_inl_eq_ker_rightHom

instance : (even d).Normal := by rw [even_eq_ker]; infer_instance

theorem even_index : (even d).index = 2 := by
  rw [even_eq_ker, Subgroup.index_ker, MonoidHom.range_eq_top.mpr SemidirectProduct.rightHom_surjective]
  let e : (⊤ : Subgroup C₂) ≃* C₂ := Subgroup.topEquiv
  rw [Nat.card_congr e.toEquiv]
  change Nat.card (Fin 2) = 2
  simp

instance : (even d).FiniteIndex := ⟨by rw [even_index]; decide⟩

def evenEquiv : Extension d ≃* even d := MonoidHom.ofInjective SemidirectProduct.inl_injective

@[simp] theorem evenEquiv_val (x : Extension d) : (evenEquiv d x : Ambient d) = inclusion d x := rfl

def evenConjugate (g : Ambient d) (x : even d) : even d :=
  ⟨g * x.val * g⁻¹, Subgroup.Normal.conj_mem inferInstance _ x.property g⟩

/-- Transport the homogeneous window count to the even subgroup. -/
def windowCount : Quasimorphism (even d) where
  toFun x := HNN.homogeneousWindowQuasimorphism (associatedIso d) ((evenEquiv d).symm x)
  defectBound := 4
  defectBound_nonneg := by norm_num
  defect_le x y := by
    have h := (HNN.homogeneousWindowQuasimorphism (associatedIso d)).defect_le
      ((evenEquiv d).symm x) ((evenEquiv d).symm y)
    simpa only [HNN.homogeneousWindowQuasimorphism_defectBound, map_mul] using h

@[simp] theorem windowCount_defectBound : (windowCount d).defectBound = 4 := rfl

@[simp] theorem windowCount_evenEquiv (x : Extension d) :
    windowCount d (evenEquiv d x) = HNN.homogeneousWindowQuasimorphism (associatedIso d) x := by
  simp [windowCount]

theorem windowCount_homogeneous : Quasimorphism.Homogeneous (windowCount d) := by
  intro x k
  change HNN.homogeneousWindowQuasimorphism (associatedIso d) ((evenEquiv d).symm (x ^ k)) = _
  rw [map_zpow]
  exact HNN.homogeneousWindowQuasimorphism_homogeneous _ _ _

private theorem conj_inclusion (g : Ambient d) (x : Extension d) :
    g * inclusion d x * g⁻¹ = inclusion d (g.left * action d g.right x * g.left⁻¹) := by
  calc
    _ = inclusion d g.left *
        (SemidirectProduct.inr g.right * inclusion d x * SemidirectProduct.inr g.right⁻¹) *
        (inclusion d g.left)⁻¹ := by
      conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right g]
      simp only [inclusion, mul_inv_rev, map_inv, mul_assoc]
    _ = _ := by
      unfold inclusion
      rw [← SemidirectProduct.inl_aut]
      simp only [map_mul, map_inv]

theorem windowCount_invariant (g : Ambient d) (x : even d) :
    windowCount d (evenConjugate d g x) = windowCount d x := by
  let y := (evenEquiv d).symm x
  have hy : x = evenEquiv d y := ((evenEquiv d).apply_symm_apply x).symm
  have he : evenConjugate d g x = evenEquiv d (g.left * action d g.right y * g.left⁻¹) := by
    apply Subtype.ext
    change g * x.val * g⁻¹ = _
    rw [hy, evenEquiv_val, conj_inclusion, evenEquiv_val]
  rw [he, hy, windowCount_evenEquiv, windowCount_evenEquiv]
  rw [Quasimorphism.map_conj _ (HNN.homogeneousWindowQuasimorphism_homogeneous _)]
  obtain hr | hr := TwoLetters.c₂_eq_one_or_marker g.right
  · simp [hr]
  · rw [hr, action_marker]
    exact (reversingData d).homogeneousWindow_extensionHom y

end

end Undec.ThreeInvolutions
