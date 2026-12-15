module

public import Undec.Group.HNN.Stems
public import Mathlib.Algebra.Group.TypeTags.Finite

/-! The free product of three involutions and its two overlapping dihedral factors. -/

@[expose] public section

namespace Undec.TwoLetters

open BinaryCoproduct
open Stems (C₂ marker marker_ne_one marker_mul_self)

/-- The free product of two involutions. -/
abbrev Dihedral := Product C₂ C₂

/-- The free product of three involutions, grouped by the first two. -/
abbrev Involutions := Product Dihedral C₂

theorem c₂_eq_one_or_marker (x : C₂) : x = 1 ∨ x = marker := by
  have h : ∀ x : C₂, x = 1 ∨ x = marker := by decide
  exact h x

def v₀ : Dihedral := left marker

def v₁ : Dihedral := right marker

def turn : Dihedral := v₀ * v₁

def u₀ : Involutions := left v₀

def u₁ : Involutions := left v₁

def u₂ : Involutions := right marker

@[simp] theorem v₀_mul_self : v₀ * v₀ = 1 := by rw [v₀, ← map_mul, marker_mul_self, map_one]

@[simp] theorem v₁_mul_self : v₁ * v₁ = 1 := by rw [v₁, ← map_mul, marker_mul_self, map_one]

@[simp] theorem u₀_mul_self : u₀ * u₀ = 1 := by rw [u₀, ← map_mul, v₀_mul_self, map_one]

@[simp] theorem u₁_mul_self : u₁ * u₁ = 1 := by rw [u₁, ← map_mul, v₁_mul_self, map_one]

@[simp] theorem u₂_mul_self : u₂ * u₂ = 1 := by rw [u₂, ← map_mul, marker_mul_self, map_one]

@[simp] theorem v₀_inv : v₀⁻¹ = v₀ := inv_eq_of_mul_eq_one_right v₀_mul_self

@[simp] theorem v₁_inv : v₁⁻¹ = v₁ := inv_eq_of_mul_eq_one_right v₁_mul_self

@[simp] theorem u₀_inv : u₀⁻¹ = u₀ := inv_eq_of_mul_eq_one_right u₀_mul_self

@[simp] theorem u₁_inv : u₁⁻¹ = u₁ := inv_eq_of_mul_eq_one_right u₁_mul_self

@[simp] theorem u₂_inv : u₂⁻¹ = u₂ := inv_eq_of_mul_eq_one_right u₂_mul_self

section Action

variable {K : Type*} [Group K]

theorem hom_ext_marker {f g : C₂ →* K} (h : f marker = g marker) : f = g := by
  apply MonoidHom.ext
  intro x
  obtain rfl | rfl := c₂_eq_one_or_marker x
  · rw [map_one, map_one]
  · exact h

def involutionHom (x : K) (hx : x * x = 1) : C₂ →* K where
  toFun c := if c = 1 then 1 else x
  map_one' := by simp
  map_mul' a b := by
    obtain rfl | rfl := c₂_eq_one_or_marker a <;>
      obtain rfl | rfl := c₂_eq_one_or_marker b <;> simp [hx]

@[simp] theorem involutionHom_marker (x : K) (hx : x * x = 1) :
    involutionHom x hx marker = x := by simp [involutionHom]

def involutionsHom (x y z : K) (hx : x * x = 1) (hy : y * y = 1) (hz : z * z = 1) :
    Involutions →* K :=
  lift (lift (involutionHom x hx) (involutionHom y hy)) (involutionHom z hz)

@[simp] theorem involutionsHom_u₀ (x y z : K) (hx : x * x = 1) (hy : y * y = 1) (hz : z * z = 1) :
    involutionsHom x y z hx hy hz u₀ = x := by simp [involutionsHom, u₀, v₀]

@[simp] theorem involutionsHom_u₁ (x y z : K) (hx : x * x = 1) (hy : y * y = 1) (hz : z * z = 1) :
    involutionsHom x y z hx hy hz u₁ = y := by simp [involutionsHom, u₁, v₁]

@[simp] theorem involutionsHom_u₂ (x y z : K) (hx : x * x = 1) (hy : y * y = 1) (hz : z * z = 1) :
    involutionsHom x y z hx hy hz u₂ = z := by simp [involutionsHom, u₂]

end Action

@[simp] theorem v₀_ne_one : v₀ ≠ 1 := fun h => marker_ne_one (left_injective (h.trans (map_one left).symm))

@[simp] theorem v₁_ne_one : v₁ ≠ 1 := fun h => marker_ne_one (right_injective (h.trans (map_one right).symm))

private def turnWord : ℕ → List (C₂ ⊕ C₂)
  | 0 => []
  | n + 1 => Sum.inl marker :: Sum.inr marker :: turnWord n

private theorem turnWord_reduced (n : ℕ) : IsReduced (turnWord n) := by
  induction n with
  | zero => exact isReduced_nil
  | succ n ih =>
    cases n with
    | zero => simp [turnWord, BinaryCoproduct.IsReduced, BinaryCoproduct.Nontrivial, side]
    | succ n =>
      exact isReduced_cons_cons.mpr ⟨marker_ne_one, by decide,
        isReduced_cons_cons.mpr ⟨marker_ne_one, by decide, ih⟩⟩

private theorem product_turnWord (n : ℕ) : product (turnWord n) = turn ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [turnWord, ih, pow_succ', turn, v₀, v₁, mul_assoc]

private theorem turn_pow_ne_one (n : ℕ) (hn : n ≠ 0) : turn ^ n ≠ 1 := by
  cases n with
  | zero => exact (hn rfl).elim
  | succ n =>
    intro h
    have he := eq_of_product_eq (turnWord_reduced (n + 1)) isReduced_nil
      ((product_turnWord (n + 1)).trans h)
    simp [turnWord] at he

theorem turn_zpow_ne_one {k : ℤ} (hk : k ≠ 0) : turn ^ k ≠ 1 := by
  cases k with
  | ofNat n =>
    have hn : n ≠ 0 := fun h => hk (by simp [h])
    simpa using turn_pow_ne_one n hn
  | negSucc n => simpa using turn_pow_ne_one (n + 1) (Nat.succ_ne_zero n)

theorem turn_zpow_injective : Function.Injective fun k : ℤ => turn ^ k := by
  intro j k h
  change turn ^ j = turn ^ k at h
  by_contra hn
  exact turn_zpow_ne_one (sub_ne_zero.mpr hn) (by rw [zpow_sub, h, mul_inv_cancel])

theorem v₁_ne_turn_zpow (k : ℤ) : v₁ ≠ turn ^ k := by
  let f : Dihedral →* C₂ := lift (MonoidHom.id C₂) (MonoidHom.id C₂)
  have h₁ : f v₁ = marker := by simp [f, v₁]
  have ht : f turn = 1 := by simp [f, turn, v₀, v₁]
  intro h
  have hi := congrArg f h
  rw [h₁, map_zpow, ht, one_zpow] at hi
  exact marker_ne_one hi

/-- Embed the second and third involutions as another copy of the dihedral product. -/
def lastPair : Dihedral →* Involutions :=
  productMap (right : C₂ →* Dihedral) (MonoidHom.id C₂)

theorem lastPair_injective : Function.Injective lastPair :=
  productMap_injective _ _ right_injective Function.injective_id

@[simp] theorem lastPair_v₀ : lastPair v₀ = u₁ := by simp [lastPair, v₀, u₁, v₁]

@[simp] theorem lastPair_v₁ : lastPair v₁ = u₂ := by simp [lastPair, v₁, u₂]

def swapPair : Dihedral →* Dihedral := lift right left

@[simp] theorem swapPair_v₀ : swapPair v₀ = v₁ := by simp [swapPair, v₀, v₁]

@[simp] theorem swapPair_v₁ : swapPair v₁ = v₀ := by simp [swapPair, v₀, v₁]

theorem swapPair_involutive : Function.Involutive swapPair := by
  have he : swapPair.comp swapPair = MonoidHom.id Dihedral := by
    apply BinaryCoproduct.hom_ext <;> apply MonoidHom.ext <;> intro x <;> simp [swapPair]
  intro x
  exact DFunLike.congr_fun he x

/-- Exchange the first and third factors, leaving the middle one fixed. -/
def swapOuter : Involutions →* Involutions :=
  lift (lift right (left.comp right)) (left.comp left)

@[simp] theorem swapOuter_u₀ : swapOuter u₀ = u₂ := by simp [swapOuter, u₀, u₂, v₀]

@[simp] theorem swapOuter_u₁ : swapOuter u₁ = u₁ := by simp [swapOuter, u₁, v₁]

@[simp] theorem swapOuter_u₂ : swapOuter u₂ = u₀ := by simp [swapOuter, u₂, u₀, v₀]

theorem swapOuter_involutive : Function.Involutive swapOuter := by
  have hh : swapOuter.comp swapOuter = MonoidHom.id Involutions := by
    apply BinaryCoproduct.hom_ext
    · apply BinaryCoproduct.hom_ext
      · ext x; simp [swapOuter]
      · ext x; simp [swapOuter]
    · ext x; simp [swapOuter]
  intro x
  exact DFunLike.congr_fun hh x

private theorem swapOuter_lastPair (x : Dihedral) : swapOuter (lastPair x) = left (swapPair x) := by
  have he : swapOuter.comp lastPair = left.comp swapPair := by
    apply BinaryCoproduct.hom_ext
    · ext x; simp [swapOuter, swapPair, lastPair]
    · ext x; simp [swapOuter, swapPair, lastPair]
  exact DFunLike.congr_fun he x

/-- Conjugating a nonzero turn in the last two involutions by `u₀` exits their factor. -/
theorem conjugated_turn_notMem_lastPair (k : ℤ) (hk : k ≠ 0) :
    u₀ * (u₁ * u₂) ^ k * u₀ ∉ lastPair.range := by
  let g := (v₁ * v₀) ^ k
  have hg : g ≠ 1 := by
    have he : v₁ * v₀ = turn⁻¹ := by simp [turn, mul_inv_rev]
    rw [show g = (v₁ * v₀) ^ k from rfl, he, inv_zpow]
    simpa using turn_zpow_ne_one hk
  let l : List (Dihedral ⊕ C₂) := [.inr marker, .inl g, .inr marker]
  have hl : IsReduced l := by
    simp [l, BinaryCoproduct.IsReduced, BinaryCoproduct.Nontrivial, List.isChain_cons_cons, side, hg]
  rintro ⟨x, hx⟩
  apply notMem_range_left_of_right_syllable hl (r := marker) (by simp [l])
  refine ⟨swapPair x, ?_⟩
  calc
    _ = swapOuter (lastPair x) := (swapOuter_lastPair x).symm
    _ = swapOuter (u₀ * (u₁ * u₂) ^ k * u₀) := congrArg swapOuter hx
    _ = product l := by
      simp only [map_mul, map_zpow, swapOuter_u₀, swapOuter_u₁, swapOuter_u₂]
      change (right marker : Involutions) * (left v₁ * left v₀) ^ k * right marker = _
      rw [← map_mul, ← map_zpow]
      simp [l, g, mul_assoc]

private def padExponent {n : ℕ} (j : Fin n) : ℤ := (j.val : ℤ) + 3

/-- The pads of Section 7.2, indexed starting at zero. -/
def pad {n : ℕ} (j : Fin n) : Involutions := u₀ * (u₁ * u₂) ^ ((j.val : ℤ) + 3) * u₀

theorem pad_eq_nat {n : ℕ} (j : Fin n) : pad j = u₀ * (u₁ * u₂) ^ (j.val + 3) * u₀ := by
  simp [pad, ← zpow_natCast]

theorem stem_eq_nat {n : ℕ} (j : Fin n) :
    Stems.stem turn j = u₂ * (u₀ * u₁) ^ (j.val + 1) * u₂ *
      (u₀ * u₁) ^ (j.val + 2) * u₂ := by
  simp [Stems.stem, u₀, u₁, u₂, turn, ← zpow_natCast]

theorem pad_notMem_lastPair {n : ℕ} (j : Fin n) : pad j ∉ lastPair.range :=
  conjugated_turn_notMem_lastPair (padExponent j) (by simp [padExponent]; omega)

theorem pads_distinct_lastPair {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (pad i)⁻¹ * pad j ∉ lastPair.range := by
  have he : (pad i)⁻¹ * pad j = u₀ * (u₁ * u₂) ^ (padExponent j - padExponent i) * u₀ := by
    simp only [pad, padExponent, mul_inv_rev, u₀_inv, zpow_sub]
    have hc : Commute ((u₁ * u₂) ^ padExponent j) (((u₁ * u₂) ^ padExponent i)⁻¹) :=
      ((Commute.refl (u₁ * u₂)).zpow_zpow _ _).inv_right
    simp only [padExponent] at hc
    have hu (x : Involutions) : u₀ * (u₀ * x) = x := by simp [← mul_assoc]
    simp only [mul_assoc, hu, hc.eq]
  rw [he]
  apply conjugated_turn_notMem_lastPair
  simp only [padExponent, ne_eq, sub_eq_zero]
  exact fun h => hij (Fin.ext (by omega))

end Undec.TwoLetters
