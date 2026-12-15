module

public import Undec.Group.HNN.ThreeInvolutionFactors
public import Undec.Group.HNN.Pads

/-! The literal associated subgroups in Section 7.2. -/

@[expose] public section

namespace Undec.TwoLetters

open BinaryCoproduct
open Stems (C₂ marker marker_ne_one)
open scoped Pointwise

variable {G : Type} [Group G] {n : ℕ}

/-- The abstract free product underlying both associated subgroups. -/
abbrev AssociationSource (n : ℕ) := Monoid.Coprod Dihedral (FreeGroup (Fin n))

/-- The first associated subgroup before embedding the three involutions in the base. -/
def stems (n : ℕ) : AssociationSource n →* Involutions :=
  FreeProductExpressions.lift left (Stems.stem turn)

theorem stems_injective : Function.Injective (stems n) :=
  Stems.stem_lift_injective turn turn_zpow_injective

/-- The first associated subgroup in the base free product. -/
def positiveLift (G : Type) [Group G] (n : ℕ) : AssociationSource n →* Product G Involutions :=
  right.comp (stems n)

/-- The second associated subgroup uses the last two involutions and the padded generators. -/
def padData (g : Fin n → G) (hn : ∀ i, g i ≠ 1) (hi : Function.Injective g) :
    Pads.Data G lastPair.range (Fin n) :=
  ⟨g, pad, hn, hi, pad_notMem_lastPair, pads_distinct_lastPair⟩

def positive (G : Type) [Group G] (n : ℕ) : Subgroup (Product G Involutions) :=
  (positiveLift G n).range

def negative (d : Pads.Data G lastPair.range (Fin n)) : Subgroup (Product G Involutions) :=
  (Pads.padLift d).range

noncomputable def positiveEquiv (G : Type) [Group G] (n : ℕ) : AssociationSource n ≃* positive G n :=
  MonoidHom.ofInjective (right_injective.comp stems_injective)

noncomputable def negativeEquiv (d : Pads.Data G lastPair.range (Fin n)) :
    AssociationSource n ≃* negative d :=
  (MulEquiv.coprodCongr (MonoidHom.ofInjective lastPair_injective) (MulEquiv.refl _)).trans
    (MonoidHom.ofInjective (Pads.pad_lift_injective d))

/-- The isomorphism which shifts the two involutions and sends each stem to its padded generator. -/
noncomputable def associatedIso (d : Pads.Data G lastPair.range (Fin n)) : positive G n ≃* negative d :=
  (positiveEquiv G n).symm.trans (negativeEquiv d)

@[simp] theorem positiveEquiv_inl (x : Dihedral) :
    ((positiveEquiv G n (Monoid.Coprod.inl x)) : Product G Involutions) = right (left x) := by
  change right (stems n (Monoid.Coprod.inl x)) = _
  simp [stems]

@[simp] theorem positiveEquiv_inr (i : Fin n) :
    ((positiveEquiv G n (Monoid.Coprod.inr (FreeGroup.of i))) : Product G Involutions) =
      right (Stems.stem turn i) := by
  change right (stems n (Monoid.Coprod.inr (FreeGroup.of i))) = _
  simp [stems]

@[simp] theorem associatedIso_positiveEquiv_inl (d : Pads.Data G lastPair.range (Fin n)) (x : Dihedral) :
    (associatedIso d (positiveEquiv G n (Monoid.Coprod.inl x)) : Product G Involutions) =
      right (lastPair x) := by
  change (negativeEquiv d ((positiveEquiv G n).symm (positiveEquiv G n _)) : Product G Involutions) = _
  rw [MulEquiv.symm_apply_apply]
  change Pads.padLift d (Monoid.Coprod.inl (MonoidHom.ofInjective lastPair_injective x)) = _
  simp [Pads.padLift, Pads.coefficient, MonoidHom.ofInjective_apply]

@[simp] theorem associatedIso_positiveEquiv_inr (d : Pads.Data G lastPair.range (Fin n)) (i : Fin n) :
    (associatedIso d (positiveEquiv G n (Monoid.Coprod.inr (FreeGroup.of i))) : Product G Involutions) =
      left (d.generator i) * right (d.pad i) := by
  change (negativeEquiv d ((positiveEquiv G n).symm (positiveEquiv G n _)) : Product G Involutions) = _
  rw [MulEquiv.symm_apply_apply]
  change Pads.padLift d (Monoid.Coprod.inr (FreeGroup.of i)) = _
  simp [Pads.padLift, Pads.attached]

private theorem turn_ne_one : turn ≠ 1 := by simpa using turn_zpow_ne_one (k := 1) one_ne_zero

private abbrev moveSyllable : C₂ ⊕ C₂ → Dihedral ⊕ C₂ :=
  Sum.map (right : C₂ →* Dihedral) (MonoidHom.id C₂)

/-- `u₀` followed by an element of the second dihedral factor begins with a left syllable. -/
private theorem exists_left_suffix (x : Dihedral) :
    ∃ g l, IsReduced (Sum.inl g :: l) ∧ product (Sum.inl g :: l) = u₀ * lastPair x := by
  obtain ⟨l, hl, hp⟩ := exists_reduced_word x
  have hred := isReduced_map (right : C₂ →* Dihedral) (MonoidHom.id C₂)
    right_injective Function.injective_id hl
  have hprod : product (l.map moveSyllable) = lastPair x := by rw [product_map, hp]; rfl
  cases l with
  | nil =>
    refine ⟨v₀, [], isReduced_singleton v₀_ne_one, ?_⟩
    simp [u₀, ← hprod]
  | cons a l =>
    cases a with
    | inl c =>
      have hc : c ≠ 1 := hl.1 (.inl c) (by simp)
      obtain rfl | rfl := c₂_eq_one_or_marker c
      · exact (hc rfl).elim
      change IsReduced (Sum.inl v₁ :: l.map moveSyllable) at hred
      change product (Sum.inl v₁ :: l.map moveSyllable) = lastPair x at hprod
      refine ⟨turn, l.map moveSyllable, ?_, ?_⟩
      · cases hr : l.map moveSyllable with
        | nil => exact isReduced_singleton turn_ne_one
        | cons a r =>
          have hh := isReduced_cons_cons.mp (hr ▸ hred)
          exact isReduced_cons_cons.mpr ⟨turn_ne_one, hh.2.1, hh.2.2⟩
      · rw [← hprod]
        simp only [product_cons, syllable_left, u₀, turn, map_mul, mul_assoc]
    | inr b =>
      simp only [List.map_cons, moveSyllable, Sum.map_inr, MonoidHom.id_apply] at hred hprod
      refine ⟨v₀, .inr b :: l.map moveSyllable, ?_, ?_⟩
      · exact isReduced_cons_cons.mpr ⟨v₀_ne_one, by simp [side], hred⟩
      · rw [← hprod]
        rfl

private def repetitions : ℕ → List (Dihedral ⊕ C₂)
  | 0 => []
  | k + 1 => .inl v₁ :: .inr marker :: repetitions k

private theorem repetitions_reduced (k : ℕ) : IsReduced (repetitions k) := by
  induction k with
  | zero => exact isReduced_nil
  | succ k ih =>
    cases k with
    | zero => simp [repetitions, BinaryCoproduct.IsReduced, BinaryCoproduct.Nontrivial, side]
    | succ k =>
      exact isReduced_cons_cons.mpr ⟨v₁_ne_one, by simp [side],
        isReduced_cons_cons.mpr ⟨marker_ne_one, by simp [side], ih⟩⟩

private theorem product_repetitions (k : ℕ) : product (repetitions k) = (u₁ * u₂) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [repetitions, ih, pow_succ', u₁, u₂, mul_assoc]

private theorem last_repetitions (k : ℕ) : (repetitions (k + 1)).getLast? = some (Sum.inr marker) := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [repetitions, List.getLast?_cons_cons] using ih

private theorem not_protected_at_single_gap (rest : List (Dihedral ⊕ C₂)) :
    ¬ Stems.Protected turn none
      (.inl turn :: .inr marker :: .inl v₁ :: .inr marker :: .inl v₁ :: rest) := by
  have hn : ¬ Stems.PowerGap turn (some (Sum.inl v₁)) := by
    rintro ⟨k, _, h⟩
    exact v₁_ne_turn_zpow k (Sum.inl.inj (Option.some.inj h))
  simp [Stems.Protected, hn]

/-- The second occurrence of `u₂` in a pad has only `u₁` on either side,
even after multiplying the pad by an element of the last two factors. -/
theorem pad_mul_lastPair_notMem_stems (j : Fin n) (x : Dihedral) : pad j * lastPair x ∉ (stems n).range := by
  obtain ⟨g, l, hl, hp⟩ := exists_left_suffix x
  let pre : List (Dihedral ⊕ C₂) := .inl turn :: .inr marker :: repetitions (j.val + 2)
  let word := pre ++ Sum.inl g :: l
  have hpre : IsReduced pre := by
    apply isReduced_cons_cons.mpr
    exact ⟨turn_ne_one, by simp [side], isReduced_cons_cons.mpr
      ⟨marker_ne_one, by simp [side], repetitions_reduced (j.val + 2)⟩⟩
  have hlast : pre.getLast? = some (Sum.inr marker) := by
    simpa only [pre, repetitions, List.getLast?_cons_cons] using last_repetitions (j.val + 1)
  have hred : IsReduced word := hpre.append hl (by simp [hlast, side])
  have hprod : product word = pad j * lastPair x := by
    rw [show word = pre ++ (Sum.inl g :: l) from rfl, product_append, hp, pad_eq_nat]
    simp only [pre, product_cons, syllable_left, syllable_right, product_repetitions]
    have he : (u₁ * u₂) ^ (j.val + 3) = (u₁ * u₂) * (u₁ * u₂) ^ (j.val + 2) := pow_succ' _ _
    rw [he]
    simp only [u₀, u₁, u₂, turn, map_mul, mul_assoc]
  intro h
  have hprotect := Stems.protected_of_mem_stem_range (n := n) turn turn_zpow_injective hred
    (show product word ∈ (stems n).range from hprod ▸ h)
  exact not_protected_at_single_gap _ hprotect

/-- The embedded base group intersects the product of the associated subgroups only at one. -/
theorem separated (g : Fin n → G) (hn : ∀ i, g i ≠ 1) (hi : Function.Injective g) :
    ∀ x ∈ (left : G →* Product G Involutions).range,
      x ∈ (negative (padData g hn hi) : Set (Product G Involutions)) *
        (positive G n : Set (Product G Involutions)) → x = 1 := by
  rintro _ ⟨w, rfl⟩ h
  obtain ⟨y, hy, z, hz, he⟩ := Set.mem_mul.mp h
  obtain ⟨p, rfl⟩ := hz
  by_cases hw : w = 1
  · simp [hw]
  · have hy' : y = left w * right ((stems n p)⁻¹) := by
      rw [map_inv, ← he]
      change y = y * right (stems n p) * (right (stems n p))⁻¹
      group
    rw [hy'] at hy
    obtain ⟨j, c, _, hc⟩ := Pads.exists_single_pad (padData g hn hi) w ((stems n p)⁻¹) hw hy
    obtain ⟨q, hq⟩ := c.property
    apply (pad_mul_lastPair_notMem_stems j q ⟨p⁻¹, ?_⟩).elim
    rw [map_inv, hc]
    change pad j * c.val = pad j * lastPair q
    rw [hq]

end Undec.TwoLetters
