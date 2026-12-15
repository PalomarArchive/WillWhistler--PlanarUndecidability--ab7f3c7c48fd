module

public import Undec.Group.HNN.TwoLetterAssociated
public import Undec.Group.HNN.HomogeneousCounts

/-! The HNN group on two letters and the two-value test word. -/

@[expose] public section

namespace Undec.TwoLetters

noncomputable section

open BinaryCoproduct
open HNNExtension (of t)
open Stems (C₂ marker)

variable {G : Type} [Group G] {n : ℕ}

abbrev Base (G : Type) [Group G] := Product G Involutions

abbrev Extension (d : Pads.Data G lastPair.range (Fin n)) :=
  HNNExtension (Base G) (positive G n) (negative d) (associatedIso d)

def stable (d : Pads.Data G lastPair.range (Fin n)) : Extension d := t⁻¹

def involution (d : Pads.Data G lastPair.range (Fin n)) : Extension d := of (right u₀)

def secondLetter (d : Pads.Data G lastPair.range (Fin n)) : Extension d :=
  (stable d)⁻¹ * involution d

def baseEmbedding (d : Pads.Data G lastPair.range (Fin n)) : G →* Extension d := of.comp left

theorem baseEmbedding_injective (d : Pads.Data G lastPair.range (Fin n)) :
    Function.Injective (baseEmbedding d) :=
  (HNNExtension.of_injective (associatedIso d)).comp left_injective

theorem conjugate_pair (d : Pads.Data G lastPair.range (Fin n)) (x : Dihedral) :
    (stable d)⁻¹ * of (right (left x)) * stable d = of (right (lastPair x)) := by
  have h := (HNNExtension.equiv_eq_conj (φ := associatedIso d)
    (positiveEquiv G n (Monoid.Coprod.inl x))).symm
  simpa only [stable, inv_inv, positiveEquiv_inl, associatedIso_positiveEquiv_inl] using h

theorem conjugate_stem (d : Pads.Data G lastPair.range (Fin n)) (j : Fin n) :
    (stable d)⁻¹ * of (right (Stems.stem turn j)) * stable d =
      baseEmbedding d (d.generator j) * of (right (d.pad j)) := by
  have h := (HNNExtension.equiv_eq_conj (φ := associatedIso d)
    (positiveEquiv G n (Monoid.Coprod.inr (FreeGroup.of j)))).symm
  simpa only [stable, inv_inv, positiveEquiv_inr, associatedIso_positiveEquiv_inr, map_mul,
    baseEmbedding, MonoidHom.comp_apply] using h

theorem generator_eq (d : Pads.Data G lastPair.range (Fin n)) (j : Fin n) :
    baseEmbedding d (d.generator j) =
      (stable d)⁻¹ * of (right (Stems.stem turn j)) * stable d * (of (right (d.pad j)))⁻¹ := by
  rw [conjugate_stem, mul_inv_cancel_right]

/-- Checking the relations on the displayed associated generators suffices for the HNN lift. -/
theorem lift_compatible (d : Pads.Data G lastPair.range (Fin n)) {K : Type*} [Group K]
    (p : Base G →* K) (a : K)
    (h₀ : a⁻¹ * p (right u₀) * a = p (right u₁))
    (h₁ : a⁻¹ * p (right u₁) * a = p (right u₂))
    (hstems : ∀ j : Fin n, a⁻¹ * p (right (Stems.stem turn j)) * a =
      p (left (d.generator j) * right (d.pad j))) :
    ∀ x : positive G n, a⁻¹ * p (x : Base G) = p ((associatedIso d x) : Base G) * a⁻¹ := by
  let e := (positiveEquiv G n).toMonoidHom
  let f := (MulAut.conj a⁻¹).toMonoidHom.comp (p.comp ((positive G n).subtype.comp e))
  let g := p.comp ((negative d).subtype.comp ((associatedIso d).toMonoidHom.comp e))
  have he : f = g := by
    apply Monoid.Coprod.hom_ext
    · apply BinaryCoproduct.hom_ext
      · apply hom_ext_marker
        change a⁻¹ * p ((positiveEquiv G n (Monoid.Coprod.inl v₀)) : Base G) * (a⁻¹)⁻¹ =
          p ((associatedIso d (positiveEquiv G n (Monoid.Coprod.inl v₀))) : Base G)
        simpa only [inv_inv, positiveEquiv_inl, associatedIso_positiveEquiv_inl, lastPair_v₀, u₀] using h₀
      · apply hom_ext_marker
        change a⁻¹ * p ((positiveEquiv G n (Monoid.Coprod.inl v₁)) : Base G) * (a⁻¹)⁻¹ =
          p ((associatedIso d (positiveEquiv G n (Monoid.Coprod.inl v₁))) : Base G)
        simpa only [inv_inv, positiveEquiv_inl, associatedIso_positiveEquiv_inl, lastPair_v₁, u₁] using h₁
    · apply FreeGroup.ext_hom
      intro j
      change a⁻¹ * p ((positiveEquiv G n (Monoid.Coprod.inr (FreeGroup.of j))) : Base G) * (a⁻¹)⁻¹ =
        p ((associatedIso d (positiveEquiv G n (Monoid.Coprod.inr (FreeGroup.of j)))) : Base G)
      simpa only [inv_inv, positiveEquiv_inr, associatedIso_positiveEquiv_inr] using hstems j
  intro x
  obtain ⟨y, rfl⟩ := (positiveEquiv G n).surjective x
  have h := DFunLike.congr_fun he y
  change a⁻¹ * p ((positiveEquiv G n y) : Base G) * (a⁻¹)⁻¹ =
    p ((associatedIso d (positiveEquiv G n y)) : Base G) at h
  rw [inv_inv] at h
  rw [← h, mul_inv_cancel_right]

theorem u₁_eq_conjugate (d : Pads.Data G lastPair.range (Fin n)) :
    (of (right u₁) : Extension d) = (stable d)⁻¹ * involution d * stable d :=
  (lastPair_v₀ ▸ conjugate_pair d v₀).symm

theorem u₂_eq_conjugate (d : Pads.Data G lastPair.range (Fin n)) :
    (of (right u₂) : Extension d) = (stable d)⁻¹ * of (right u₁) * stable d :=
  (lastPair_v₁ ▸ conjugate_pair d v₁).symm

@[simp] theorem involution_mul_self (d : Pads.Data G lastPair.range (Fin n)) :
    involution d * involution d = 1 := by
  rw [involution, ← map_mul, ← map_mul, u₀_mul_self, map_one, map_one]

@[simp] theorem involution_inv (d : Pads.Data G lastPair.range (Fin n)) :
    (involution d)⁻¹ = involution d := inv_eq_of_mul_eq_one_right (involution_mul_self d)

/-- The inverse of the first letter is a positive word in the two letters. -/
theorem stable_inverse_positive (d : Pads.Data G lastPair.range (Fin n)) :
    (stable d)⁻¹ = secondLetter d * stable d * secondLetter d := by
  symm
  calc
    _ = (stable d)⁻¹ * (involution d * involution d) := by unfold secondLetter; group
    _ = _ := by simp

/-- The inverse of the second letter is a positive word in the two letters. -/
theorem second_inverse_positive (d : Pads.Data G lastPair.range (Fin n)) :
    (secondLetter d)⁻¹ = stable d * secondLetter d * stable d := by
  simp [secondLetter, mul_inv_rev]

/-- It suffices to put the images of a stable letter and the initial involution in a subgroup. -/
theorem generated_by_stable_involution (d : Pads.Data G lastPair.range (Fin n))
    (hgen : Subgroup.closure (Set.range d.generator) = ⊤) (S : Subgroup (Extension d))
    (hs : stable d ∈ S) (hu : involution d ∈ S) : S = ⊤ := by
  have hu₁ : of (right u₁) ∈ S := by
    rw [u₁_eq_conjugate d]
    exact S.mul_mem (S.mul_mem (S.inv_mem hs) hu) hs
  have hu₂ : of (right u₂) ∈ S := by
    rw [u₂_eq_conjugate d]
    exact S.mul_mem (S.mul_mem (S.inv_mem hs) hu₁) hs
  let f : Dihedral →* Extension d := of.comp (right.comp left)
  have hf : f.range ≤ S := by
    apply range_le_of_factors f S
    · intro x
      obtain rfl | rfl := c₂_eq_one_or_marker x
      · simp [f]
      · exact hu
    · intro x
      obtain rfl | rfl := c₂_eq_one_or_marker x
      · simp [f]
      · exact hu₁
  let f' : Involutions →* Extension d := of.comp right
  have hf' : f'.range ≤ S := by
    apply range_le_of_factors f' S
    · intro x
      exact hf ⟨x, rfl⟩
    · intro x
      obtain rfl | rfl := c₂_eq_one_or_marker x
      · simp [f']
      · exact hu₂
  have hg : ∀ g, baseEmbedding d g ∈ S := by
    intro g
    have hcl : Subgroup.closure (Set.range d.generator) ≤ S.comap (baseEmbedding d) := by
      rw [Subgroup.closure_le]
      rintro _ ⟨j, rfl⟩
      change baseEmbedding d (d.generator j) ∈ S
      rw [generator_eq]
      exact S.mul_mem (S.mul_mem (S.mul_mem (S.inv_mem hs) (hf' ⟨_, rfl⟩)) hs)
        (S.inv_mem (hf' ⟨_, rfl⟩))
    exact hcl (hgen.symm ▸ Subgroup.mem_top g)
  have ho : (of : Base G →* Extension d).range ≤ S := by
    apply range_le_of_factors of S hg
    intro x
    exact hf' ⟨x, rfl⟩
  apply (Subgroup.eq_top_iff' S).mpr
  intro x
  induction x using HNNExtension.induction_on with
  | of g => exact ho ⟨g, rfl⟩
  | t => simpa only [stable, inv_inv] using S.inv_mem hs
  | mul x y hx hy => exact S.mul_mem hx hy
  | inv x hx => exact S.inv_mem hx

/-- The two positive letters generate the extension. -/
theorem letters_generate (d : Pads.Data G lastPair.range (Fin n))
    (hgen : Subgroup.closure (Set.range d.generator) = ⊤) :
    Subgroup.closure {stable d, secondLetter d} = ⊤ := by
  let S := Subgroup.closure {stable d, secondLetter d}
  have hs : stable d ∈ S := Subgroup.subset_closure (by simp)
  have hb : secondLetter d ∈ S := Subgroup.subset_closure (by simp)
  have hu := S.mul_mem hs hb
  exact generated_by_stable_involution d hgen S hs (by simpa [secondLetter, mul_assoc] using hu)

/-- The pair-count test word in the actual group on two letters. -/
theorem pair_test_word (g : Fin n → G) (hn : ∀ i, g i ≠ 1) (hi : Function.Injective g) (w : G) :
    let d := padData g hn hi
    (w = 1 → HNN.pairTestWord (associatedIso d) (left w) = 1) ∧
    (w ≠ 1 → HNN.homogeneousPairQuasimorphism (associatedIso d)
      (HNN.pairTestWord (associatedIso d) (left w)) = 1) := by
  dsimp only
  let C := (left : G →* Base G).range
  let x : C := ⟨left w, ⟨w, rfl⟩⟩
  have h := HNN.test_words (associatedIso (padData g hn hi)) (separated g hn hi) x
  constructor
  · intro hw
    exact (h.1 (Subtype.ext (by simp [x, hw]))).1
  · intro hw
    have hx : x ≠ 1 := fun he => hw (left_injective ((congrArg Subtype.val he).trans (map_one left).symm))
    exact (h.2 hx).1

end

end Undec.TwoLetters
