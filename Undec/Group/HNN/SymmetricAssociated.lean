module

public import Undec.Group.HNN.SymmetricPads
public import Undec.Group.HNN.StableLetterSymmetry

/-! The actual symmetric associated subgroups of Section 7.3. -/

@[expose] public section

namespace Undec.ThreeInvolutions

open TwoLetters (Involutions Dihedral v₀ v₁ u₀ u₁ u₂ turn stems swapOuter swapPair AssociationSource)
open BinaryCoproduct (left right Product)
open Monoid.Coprod (inl inr)
open scoped Pointwise

variable {G : Type} [Group G] {n : ℕ}

/-- The input group has displayed, distinct nonidentity generators. -/
structure Data (G : Type) [Group G] (n : ℕ) where
  generator : Fin n → G
  generator_ne_one : ∀ i, generator i ≠ 1
  generator_injective : Function.Injective generator

abbrev Tail (G : Type) [Group G] := Product G Involutions

abbrev Base (G : Type) [Group G] := Product G (Tail G)

def firstCopy : G →* Base G := left

def secondCopy : G →* Base G := right.comp left

def involutionsBase : Involutions →* Base G := right.comp right

/-- The involution of the base exchanging the copies of `G` and the outside involutions. -/
def baseFlip : Base G →* Base G :=
  BinaryCoproduct.lift secondCopy
    (BinaryCoproduct.lift firstCopy (involutionsBase.comp swapOuter))

@[simp] theorem baseFlip_firstCopy (g : G) : baseFlip (firstCopy g) = secondCopy g := by
  simp [baseFlip, firstCopy]

@[simp] theorem baseFlip_secondCopy (g : G) : baseFlip (secondCopy g) = firstCopy g := by
  simp [baseFlip, secondCopy]

@[simp] theorem baseFlip_involutionsBase (x : Involutions) :
    baseFlip (involutionsBase (G := G) x) = involutionsBase (swapOuter x) := by
  simp [baseFlip, involutionsBase]

@[simp] theorem baseFlip_baseFlip (x : Base G) : baseFlip (baseFlip x) = x := by
  have h : (baseFlip (G := G)).comp baseFlip = MonoidHom.id _ := by
    apply BinaryCoproduct.hom_ext
    · apply MonoidHom.ext
      intro g
      change baseFlip (baseFlip (firstCopy g)) = firstCopy g
      simp
    · apply BinaryCoproduct.hom_ext
      · apply MonoidHom.ext
        intro g
        change baseFlip (baseFlip (secondCopy g)) = secondCopy g
        simp
      · apply MonoidHom.ext
        intro x
        change baseFlip (baseFlip (involutionsBase (G := G) x)) = involutionsBase x
        simp [TwoLetters.swapOuter_involutive x]
  exact DFunLike.congr_fun h x

def baseFlipEquiv : Base G ≃* Base G :=
  { (baseFlip (G := G)) with
    toFun := baseFlip
    invFun := baseFlip
    left_inv := baseFlip_baseFlip
    right_inv := baseFlip_baseFlip }

def coeffMap (G : Type) [Group G] (n : ℕ) : AssociationSource n →* Tail G :=
  right.comp (swapOuter.comp (stems n))

theorem coeffMap_injective : Function.Injective (coeffMap G n) :=
  BinaryCoproduct.right_injective.comp (TwoLetters.swapOuter_involutive.injective.comp TwoLetters.stems_injective)

def padData (d : Data G n) : Pads.Data G (coeffMap G n).range (Fin n) where
  generator := d.generator
  pad j := right (symmetricPad j)
  generator_ne_one := d.generator_ne_one
  generator_injective := d.generator_injective
  pad_notMem j := by
    rintro ⟨s, hs⟩
    change right (swapOuter (stems n s)) = right (symmetricPad j) at hs
    have he := BinaryCoproduct.right_injective hs
    exact pad_notMem_stems_mul_mirror j (Set.mem_mul.mpr
      ⟨1, (stems n).range.one_mem, swapOuter (stems n s), ⟨s, rfl⟩, by rw [one_mul, he]⟩)
  pad_distinct i j hij := by
    rintro ⟨s, hs⟩
    change right (swapOuter (stems n s)) = (right (symmetricPad i))⁻¹ * right (symmetricPad j) at hs
    rw [← map_inv, ← map_mul] at hs
    exact pads_distinct_mirror i j hij ⟨s, BinaryCoproduct.right_injective hs⟩

abbrev Source (n : ℕ) := Monoid.Coprod (AssociationSource n) (FreeGroup (Fin n))

def negative (d : Data G n) : Subgroup (Base G) := (Pads.padLift (padData d)).range

def positive (d : Data G n) : Subgroup (Base G) := (negative d).map baseFlip

noncomputable section

variable (d : Data G n)

def negativeEquiv : Source n ≃* negative d :=
  (MulEquiv.coprodCongr (MonoidHom.ofInjective coeffMap_injective) (MulEquiv.refl _)).trans
    (MonoidHom.ofInjective (Pads.pad_lift_injective (padData d)))

def positiveEquiv : Source n ≃* positive d :=
  (negativeEquiv d).trans ((negative d).equivMapOfInjective baseFlip (
    show Function.Injective (baseFlip (G := G)) from (baseFlipEquiv (G := G)).injective))

@[simp] theorem positiveEquiv_baseFlip (s : Source n) :
    (positiveEquiv d s : Base G) = baseFlip (negativeEquiv d s : Base G) := rfl

@[simp] theorem negativeEquiv_inl (s : AssociationSource n) :
    (negativeEquiv d (inl s) : Base G) = involutionsBase (swapOuter (stems n s)) := by
  change Pads.padLift (padData d) (inl (MonoidHom.ofInjective coeffMap_injective s)) = _
  rw [Pads.padLift, FreeProductExpressions.lift_inl]
  rfl

@[simp] theorem negativeEquiv_inr (j : Fin n) :
    (negativeEquiv d (inr (FreeGroup.of j)) : Base G) =
      firstCopy (d.generator j) * involutionsBase (symmetricPad j) := by
  change Pads.padLift (padData d) (inr (FreeGroup.of j)) = _
  simp [Pads.padLift, Pads.attached, padData, firstCopy, involutionsBase]

@[simp] theorem positiveEquiv_inl (s : AssociationSource n) :
    (positiveEquiv d (inl s) : Base G) = involutionsBase (stems n s) := by
  simp [TwoLetters.swapOuter_involutive (stems n s)]

@[simp] theorem positiveEquiv_inr (j : Fin n) :
    (positiveEquiv d (inr (FreeGroup.of j)) : Base G) =
      secondCopy (d.generator j) * involutionsBase ((symmetricPad j)⁻¹) := by simp

/-- Exchange the two involutions in the first factor and the two free groups. -/
def sourceFlip (n : ℕ) : Source n →* Source n :=
  Monoid.Coprod.lift (Monoid.Coprod.lift (inl.comp (inl.comp swapPair)) inr) (inl.comp inr)

@[simp] theorem sourceFlip_inl_inl (x : Dihedral) :
    sourceFlip n (inl (inl x)) = inl (inl (swapPair x)) := by simp [sourceFlip]

@[simp] theorem sourceFlip_inl_inr (w : FreeGroup (Fin n)) : sourceFlip n (inl (inr w)) = inr w := by
  simp [sourceFlip]

@[simp] theorem sourceFlip_inr (w : FreeGroup (Fin n)) : sourceFlip n (inr w) = inl (inr w) := by
  simp [sourceFlip]

@[simp] theorem sourceFlip_sourceFlip (x : Source n) : sourceFlip n (sourceFlip n x) = x := by
  have h : (sourceFlip n).comp (sourceFlip n) = MonoidHom.id _ := by
    apply Monoid.Coprod.hom_ext
    · apply Monoid.Coprod.hom_ext
      · apply MonoidHom.ext
        intro x
        simp [TwoLetters.swapPair_involutive x]
      · apply MonoidHom.ext
        intro x
        simp
    · apply MonoidHom.ext
      intro x
      simp
  exact DFunLike.congr_fun h x

def sourceFlipEquiv (n : ℕ) : Source n ≃* Source n :=
  { sourceFlip n with
    toFun := sourceFlip n
    invFun := sourceFlip n
    left_inv := sourceFlip_sourceFlip
    right_inv := sourceFlip_sourceFlip }

/-- The prescribed isomorphism of the two associated subgroups. -/
def associatedIso : positive d ≃* negative d :=
  (positiveEquiv d).symm.trans ((sourceFlipEquiv n).trans (negativeEquiv d))

@[simp] theorem associatedIso_positiveEquiv (x : Source n) :
    associatedIso d (positiveEquiv d x) = negativeEquiv d (sourceFlip n x) := by
  simp [associatedIso, sourceFlipEquiv]

theorem baseFlip_mem_negative_iff (x : Base G) : baseFlip x ∈ negative d ↔ x ∈ positive d := by
  constructor
  · intro h
    exact ⟨baseFlip x, h, baseFlip_baseFlip x⟩
  · rintro ⟨x, hx, rfl⟩
    simpa using hx

/-- The base symmetry reverses the prescribed isomorphism. -/
def reversingData : HNN.ReversingData (associatedIso d) where
  base := baseFlipEquiv
  base_involutive := baseFlip_baseFlip
  swap := baseFlip_mem_negative_iff d
  compatible := by
    intro x
    obtain ⟨y, rfl⟩ := (positiveEquiv d).surjective x
    have h₁ : associatedIso d (positiveEquiv d (sourceFlip n y)) = negativeEquiv d y := by simp
    have h₂ : ((associatedIso d).symm (negativeEquiv d y) : Base G) =
        baseFlip (negativeEquiv d (sourceFlip n y) : Base G) := by
      rw [← h₁, MulEquiv.symm_apply_apply, positiveEquiv_baseFlip]
    change baseFlip (associatedIso d (positiveEquiv d y) : Base G) = _
    rw [associatedIso_positiveEquiv]
    refine h₂.symm.trans (congrArg Subtype.val (congrArg (associatedIso d).symm (Subtype.ext ?_)))
    change (negativeEquiv d y : Base G) = baseFlip (positiveEquiv d y : Base G)
    simp

private theorem positive_le_right_range : positive d ≤ (right : Tail G →* Base G).range := by
  let f : Source n →* Base G := (positive d).subtype.comp (positiveEquiv d).toMonoidHom
  have hfactor (s : Source n) : f s ∈ (right : Tail G →* Base G).range := by
    induction s using Monoid.Coprod.induction_on with
    | inl x =>
      change (positiveEquiv d (inl x) : Base G) ∈ (right : Tail G →* Base G).range
      rw [positiveEquiv_inl]
      exact ⟨right (stems n x), rfl⟩
    | inr w =>
      let H := ((right : Tail G →* Base G).range).comap (f.comp inr)
      have h : Subgroup.closure (Set.range FreeGroup.of) ≤ H := by
        rw [Subgroup.closure_le]
        rintro _ ⟨j, rfl⟩
        change (positiveEquiv d (inr (FreeGroup.of j)) : Base G) ∈ (right : Tail G →* Base G).range
        rw [positiveEquiv_inr]
        exact (right : Tail G →* Base G).range.mul_mem ⟨left _, rfl⟩ ⟨right _, rfl⟩
      exact h ((FreeGroup.closure_range_of (Fin n)).symm ▸ Subgroup.mem_top w)
    | mul a b ha hb =>
      rw [map_mul]
      exact (right : Tail G →* Base G).range.mul_mem ha hb
  intro x hx
  obtain ⟨y, hy⟩ := (positiveEquiv d).surjective ⟨x, hx⟩
  have he : f y = x := congrArg Subtype.val hy
  exact he ▸ hfactor y

/-- The first copy of the base group is separated from the two associated subgroups. -/
theorem separated : ∀ x ∈ (firstCopy : G →* Base G).range,
    x ∈ (negative d : Set (Base G)) * (positive d : Set (Base G)) → x = 1 := by
  rintro _ ⟨w, rfl⟩ h
  obtain ⟨y, hy, z, hz, he⟩ := Set.mem_mul.mp h
  by_cases hw : w = 1
  · simp [hw]
  · have hzy : z = y⁻¹ * firstCopy w := by rw [← he, inv_mul_cancel_left]
    have hyflip : baseFlip y ∈ positive d := ⟨y, hy, rfl⟩
    have hzflip : baseFlip z ∈ negative d := (baseFlip_mem_negative_iff d z).2 hz
    have hright : baseFlip z ∈ (right : Tail G →* Base G).range := by
      rw [hzy, map_mul, map_inv, baseFlip_firstCopy]
      exact (right : Tail G →* Base G).range.mul_mem
        ((right : Tail G →* Base G).range.inv_mem (positive_le_right_range d hyflip)) ⟨left w, rfl⟩
    obtain ⟨z₀, hz₀⟩ := hright
    rw [← hz₀] at hzflip
    obtain ⟨s, hs⟩ := Pads.mem_of_right_mem_padLift (padData d) hzflip
    have hz' : z = involutionsBase (stems n s) := by
      have hh := congrArg baseFlip hz₀
      change baseFlip (right z₀) = baseFlip (baseFlip z) at hh
      rw [← hs, baseFlip_baseFlip] at hh
      change baseFlip (involutionsBase (swapOuter (stems n s))) = z at hh
      simpa [TwoLetters.swapOuter_involutive (stems n s)] using hh.symm
    have hy' : y = left w * right (right ((stems n s)⁻¹)) := by
      rw [(right : Involutions →* Tail G).map_inv _, (right : Tail G →* Base G).map_inv _]
      change y = firstCopy w * (involutionsBase (stems n s))⁻¹
      rw [← he, hz']
      group
    rw [hy'] at hy
    obtain ⟨j, c, _, hc⟩ := Pads.exists_single_pad (padData d) w (right ((stems n s)⁻¹)) hw hy
    obtain ⟨p, hp⟩ := c.property
    have heq : (stems n s)⁻¹ = symmetricPad j * swapOuter (stems n p) := by
      change right ((stems n s)⁻¹) = right (symmetricPad j) * c.val at hc
      rw [← hp] at hc
      change right ((stems n s)⁻¹) = right (symmetricPad j) * right (swapOuter (stems n p)) at hc
      rw [← map_mul] at hc
      exact BinaryCoproduct.right_injective hc
    apply (pad_notMem_stems_mul_mirror j (Set.mem_mul.mpr
      ⟨(stems n s)⁻¹, ⟨s⁻¹, map_inv _ _⟩, (swapOuter (stems n p))⁻¹,
        (mirrorStems n).inv_mem ⟨p, rfl⟩, by rw [heq, mul_inv_cancel_right]⟩)).elim

end

end Undec.ThreeInvolutions
