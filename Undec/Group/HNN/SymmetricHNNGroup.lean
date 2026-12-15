module

public import Undec.Group.HNN.SymmetricAssociated

/-! The symmetric HNN extension before adjoining the reflection. -/

@[expose] public section

namespace Undec.ThreeInvolutions

open TwoLetters (Involutions Dihedral v₀ v₁ u₀ u₁ u₂ turn stems swapOuter)
open Stems (C₂ marker)
open BinaryCoproduct (left right)
open HNNExtension (of t)
open Monoid.Coprod (inl inr)

noncomputable section

variable {G : Type} [Group G] {n : ℕ} (d : Data G n)

abbrev Extension := HNNExtension (Base G) (positive d) (negative d) (associatedIso d)

def stable : Extension d := t⁻¹

/-- The involution fixed by the symmetry, called `u₀` in Section 7.3. -/
def middle : Extension d := of (involutionsBase u₁)

def firstEmbedding : G →* Extension d := of.comp firstCopy

def secondEmbedding : G →* Extension d := of.comp secondCopy

@[simp] theorem middle_mul_self : middle d * middle d = 1 := by
  rw [middle, ← map_mul, ← map_mul, TwoLetters.u₁_mul_self, map_one, map_one]

def flip : Extension d ≃* Extension d := (reversingData d).extension

@[simp] theorem flip_stable : flip d (stable d) = (stable d)⁻¹ := by
  simp [flip, stable]

@[simp] theorem flip_middle : flip d (middle d) = middle d := by
  simp only [flip, HNN.ReversingData.extension_apply, middle, HNN.ReversingData.extensionHom_of]
  change of (baseFlip (involutionsBase u₁)) = _
  simp

private theorem stems_inl (x : Dihedral) : stems n (inl x) = left x := by
  simp [stems]

private theorem stems_inr (j : Fin n) : stems n (inr (FreeGroup.of j)) = Stems.stem turn j := by
  simp [stems]

theorem conjugate_u₀ : (stable d)⁻¹ * of (involutionsBase u₀) * stable d = middle d := by
  have h := (HNNExtension.equiv_eq_conj (φ := associatedIso d)
    (positiveEquiv d (inl (inl v₀)))).symm
  simpa only [positiveEquiv_inl, stems_inl, associatedIso_positiveEquiv,
    sourceFlip_inl_inl, negativeEquiv_inl, TwoLetters.swapPair_v₀,
    show (left v₀ : Involutions) = u₀ from rfl, show (left v₁ : Involutions) = u₁ from rfl,
    TwoLetters.swapOuter_u₁, stable, inv_inv, middle] using h

theorem conjugate_u₁ : (stable d)⁻¹ * middle d * stable d = of (involutionsBase u₂) := by
  have h := (HNNExtension.equiv_eq_conj (φ := associatedIso d)
    (positiveEquiv d (inl (inl v₁)))).symm
  simpa only [positiveEquiv_inl, stems_inl, associatedIso_positiveEquiv,
    sourceFlip_inl_inl, negativeEquiv_inl, TwoLetters.swapPair_v₁,
    show (left v₀ : Involutions) = u₀ from rfl, show (left v₁ : Involutions) = u₁ from rfl,
    TwoLetters.swapOuter_u₀, stable, inv_inv, middle] using h

theorem u₀_eq : (of (involutionsBase u₀) : Extension d) = stable d * middle d * (stable d)⁻¹ := by
  rw [← conjugate_u₀ d]
  group

theorem conjugate_stem (j : Fin n) :
    (stable d)⁻¹ * of (involutionsBase (Stems.stem turn j)) * stable d =
      firstEmbedding d (d.generator j) * of (involutionsBase (symmetricPad j)) := by
  have h := (HNNExtension.equiv_eq_conj (φ := associatedIso d)
    (positiveEquiv d (inl (inr (FreeGroup.of j))))).symm
  simpa only [positiveEquiv_inl, stems_inr, associatedIso_positiveEquiv,
    sourceFlip_inl_inr, negativeEquiv_inr, stable, inv_inv, firstEmbedding, MonoidHom.comp_apply,
    map_mul] using h

theorem generator_first_eq (j : Fin n) : firstEmbedding d (d.generator j) =
    (stable d)⁻¹ * of (involutionsBase (Stems.stem turn j)) * stable d *
      (of (involutionsBase (symmetricPad j)))⁻¹ := by
  rw [conjugate_stem, mul_inv_cancel_right]

theorem conjugate_second_generator (j : Fin n) :
    (stable d)⁻¹ * (secondEmbedding d (d.generator j) * (of (involutionsBase (symmetricPad j)))⁻¹) *
      stable d = of (involutionsBase (swapOuter (Stems.stem turn j))) := by
  have h := (HNNExtension.equiv_eq_conj (φ := associatedIso d)
    (positiveEquiv d (inr (FreeGroup.of j)))).symm
  simpa only [positiveEquiv_inr, associatedIso_positiveEquiv, sourceFlip_inr, negativeEquiv_inl,
    stems_inr, stable, inv_inv, secondEmbedding, MonoidHom.comp_apply, map_mul, map_inv] using h

theorem generator_second_eq (j : Fin n) : secondEmbedding d (d.generator j) =
    stable d * of (involutionsBase (swapOuter (Stems.stem turn j))) * (stable d)⁻¹ *
      of (involutionsBase (symmetricPad j)) := by
  rw [← conjugate_second_generator]
  group

/-- Checking the symmetric HNN relation on the two involutions, stems and padded generators. -/
theorem lift_compatible {K : Type*} [Group K] (p : Base G →* K) (a : K)
    (h₀ : a⁻¹ * p (involutionsBase u₀) * a = p (involutionsBase u₁))
    (h₁ : a⁻¹ * p (involutionsBase u₁) * a = p (involutionsBase u₂))
    (hstem : ∀ j : Fin n, a⁻¹ * p (involutionsBase (Stems.stem turn j)) * a =
      p (firstCopy (d.generator j) * involutionsBase (symmetricPad j)))
    (hpad : ∀ j : Fin n, a⁻¹ * p (secondCopy (d.generator j) * involutionsBase ((symmetricPad j)⁻¹)) * a =
      p (involutionsBase (swapOuter (Stems.stem turn j)))) :
    ∀ x : positive d, a⁻¹ * p (x : Base G) = p ((associatedIso d x) : Base G) * a⁻¹ := by
  let e := (positiveEquiv d).toMonoidHom
  let f := (MulAut.conj a⁻¹).toMonoidHom.comp (p.comp ((positive d).subtype.comp e))
  let g := p.comp ((negative d).subtype.comp ((associatedIso d).toMonoidHom.comp e))
  have check (x : Source n) : f x = g x ↔
      a⁻¹ * p (positiveEquiv d x : Base G) * a = p (negativeEquiv d (sourceFlip n x) : Base G) := by
    change a⁻¹ * p (positiveEquiv d x : Base G) * (a⁻¹)⁻¹ =
      p (associatedIso d (positiveEquiv d x) : Base G) ↔ _
    rw [inv_inv, associatedIso_positiveEquiv]
  have he : f = g := by
    apply Monoid.Coprod.hom_ext
    · apply Monoid.Coprod.hom_ext
      · apply BinaryCoproduct.hom_ext
        · apply TwoLetters.hom_ext_marker
          apply (check (inl (inl v₀))).mpr
          simpa only [positiveEquiv_inl, stems_inl, sourceFlip_inl_inl, negativeEquiv_inl,
            TwoLetters.swapPair_v₀, show (left v₀ : Involutions) = u₀ from rfl,
            show (left v₁ : Involutions) = u₁ from rfl, TwoLetters.swapOuter_u₁] using h₀
        · apply TwoLetters.hom_ext_marker
          apply (check (inl (inl v₁))).mpr
          simpa only [positiveEquiv_inl, stems_inl, sourceFlip_inl_inl, negativeEquiv_inl,
            TwoLetters.swapPair_v₁, show (left v₀ : Involutions) = u₀ from rfl,
            show (left v₁ : Involutions) = u₁ from rfl, TwoLetters.swapOuter_u₀] using h₁
      · apply FreeGroup.ext_hom
        intro j
        apply (check (inl (inr (FreeGroup.of j)))).mpr
        simpa only [positiveEquiv_inl, stems_inr, sourceFlip_inl_inr, negativeEquiv_inr] using hstem j
    · apply FreeGroup.ext_hom
      intro j
      apply (check (inr (FreeGroup.of j))).mpr
      simpa only [positiveEquiv_inr, sourceFlip_inr, negativeEquiv_inl, stems_inr] using hpad j
  intro x
  obtain ⟨y, rfl⟩ := (positiveEquiv d).surjective x
  rw [associatedIso_positiveEquiv, ← (check y).mp (DFunLike.congr_fun he y), mul_inv_cancel_right]

private theorem subgroup_contains_range_of_generators (hgen : Subgroup.closure (Set.range d.generator) = ⊤)
    (S : Subgroup (Extension d)) (f : G →* Extension d) (h : ∀ j, f (d.generator j) ∈ S) :
    ∀ g, f g ∈ S := by
  have hcl : Subgroup.closure (Set.range d.generator) ≤ S.comap f := by
    rw [Subgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    exact h j
  exact fun g => hcl (hgen.symm ▸ Subgroup.mem_top g)

theorem generated_by_stable_middle (hgen : Subgroup.closure (Set.range d.generator) = ⊤)
    (S : Subgroup (Extension d)) (hs : stable d ∈ S) (hu : middle d ∈ S) : S = ⊤ := by
  have hu₀ : of (involutionsBase u₀) ∈ S := by
    rw [u₀_eq d]
    exact S.mul_mem (S.mul_mem hs hu) (S.inv_mem hs)
  have hu₂ : of (involutionsBase u₂) ∈ S := by
    rw [← conjugate_u₁ d]
    exact S.mul_mem (S.mul_mem (S.inv_mem hs) hu) hs
  let f : Dihedral →* Extension d := of.comp (involutionsBase.comp left)
  have hf : f.range ≤ S := by
    apply BinaryCoproduct.range_le_of_factors f S
    · intro x
      obtain rfl | rfl := TwoLetters.c₂_eq_one_or_marker x
      · simp [f]
      · exact hu₀
    · intro x
      obtain rfl | rfl := TwoLetters.c₂_eq_one_or_marker x
      · simp [f]
      · exact hu
  let f' : Involutions →* Extension d := of.comp involutionsBase
  have hf' : f'.range ≤ S := by
    apply BinaryCoproduct.range_le_of_factors f' S
    · intro x
      exact hf ⟨x, rfl⟩
    · intro x
      obtain rfl | rfl := TwoLetters.c₂_eq_one_or_marker x
      · simp [f']
      · exact hu₂
  have hg₀ : ∀ g, firstEmbedding d g ∈ S := subgroup_contains_range_of_generators d hgen S _ (by
    intro j
    rw [generator_first_eq]
    exact S.mul_mem (S.mul_mem (S.mul_mem (S.inv_mem hs) (hf' ⟨_, rfl⟩)) hs) (S.inv_mem (hf' ⟨_, rfl⟩)))
  have hg₁ : ∀ g, secondEmbedding d g ∈ S := subgroup_contains_range_of_generators d hgen S _ (by
    intro j
    rw [generator_second_eq]
    exact S.mul_mem (S.mul_mem (S.mul_mem hs (hf' ⟨_, rfl⟩)) (S.inv_mem hs)) (hf' ⟨_, rfl⟩))
  have htail : (of.comp right : Tail G →* Extension d).range ≤ S := by
    apply BinaryCoproduct.range_le_of_factors _ S hg₁
    intro x
    exact hf' ⟨x, rfl⟩
  have hbase : (of : Base G →* Extension d).range ≤ S := by
    apply BinaryCoproduct.range_le_of_factors _ S hg₀
    intro x
    exact htail ⟨x, rfl⟩
  apply (Subgroup.eq_top_iff' S).mpr
  intro x
  induction x using HNNExtension.induction_on with
  | of x => exact hbase ⟨x, rfl⟩
  | t => simpa only [stable, inv_inv] using S.inv_mem hs
  | mul a b ha hb => exact S.mul_mem ha hb
  | inv a ha => exact S.inv_mem ha

/-- The pair and window test words of the symmetric extension detect the input element. -/
theorem test_words (w : G) :
    (w = 1 → HNN.pairTestWord (associatedIso d) (firstCopy w) = 1 ∧
      HNN.windowTestWord (associatedIso d) (firstCopy w) = 1) ∧
    (w ≠ 1 → HNN.homogeneousPairQuasimorphism (associatedIso d)
      (HNN.pairTestWord (associatedIso d) (firstCopy w)) = 1 ∧
      HNN.homogeneousWindowQuasimorphism (associatedIso d)
        (HNN.windowTestWord (associatedIso d) (firstCopy w)) = 2) := by
  let C := (firstCopy : G →* Base G).range
  let x : C := ⟨firstCopy w, ⟨w, rfl⟩⟩
  have h := HNN.test_words (associatedIso d) (separated d) x
  constructor
  · intro hw
    exact h.1 (Subtype.ext (by simp [x, hw]))
  · intro hw
    have hx : x ≠ 1 := fun he => hw (BinaryCoproduct.left_injective
      ((congrArg Subtype.val he).trans (map_one firstCopy).symm))
    exact h.2 hx

end

end Undec.ThreeInvolutions
