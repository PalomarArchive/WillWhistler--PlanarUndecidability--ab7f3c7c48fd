module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-! Quasimorphisms and the product estimates used by the switch lemma. -/

@[expose] public section

namespace Undec

/-- A real-valued quasimorphism with a specified upper bound for its defect. -/
structure Quasimorphism (G : Type*) [Group G] where
  toFun : G → ℝ
  defectBound : ℝ
  defectBound_nonneg : 0 ≤ defectBound
  defect_le : ∀ x y, |toFun (x * y) - toFun x - toFun y| ≤ defectBound

namespace Quasimorphism

variable {G : Type*} [Group G]

instance : CoeFun (Quasimorphism G) (fun _ => G → ℝ) := ⟨toFun⟩

/-- Antisymmetric functions take opposite values on inverse elements. -/
def Antisymmetric (f : G → ℝ) : Prop := ∀ g, f g⁻¹ = -f g

/-- Homogeneous functions scale by the exponent on integer powers. -/
def Homogeneous (f : G → ℝ) : Prop := ∀ (g : G) (k : ℤ), f (g ^ k) = (k : ℝ) * f g

theorem Antisymmetric.map_one {f : G → ℝ} (h : Antisymmetric f) : f 1 = 0 := by
  have h₁ := h 1
  rw [inv_one] at h₁
  linarith

theorem Homogeneous.antisymmetric {f : G → ℝ} (h : Homogeneous f) : Antisymmetric f :=
  fun g => by simpa using h g (-1)

theorem Homogeneous.map_one {f : G → ℝ} (h : Homogeneous f) : f 1 = 0 :=
  h.antisymmetric.map_one

theorem Homogeneous.map_pow {f : G → ℝ} (h : Homogeneous f) (g : G) (k : ℕ) :
    f (g ^ k) = (k : ℝ) * f g := by
  simpa only [zpow_natCast, Int.cast_natCast] using h g (k : ℤ)

theorem Homogeneous.map_eq_zero_of_isOfFinOrder {f : G → ℝ} (h : Homogeneous f)
    {g : G} (hg : IsOfFinOrder g) : f g = 0 := by
  obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
  have hvalue := h.map_pow g k
  rw [hpow, h.map_one] at hvalue
  exact (mul_eq_zero.mp hvalue.symm).resolve_left (Nat.cast_ne_zero.mpr hk.ne')

variable (f : Quasimorphism G)

theorem add_sub_defect_le (x y : G) : f x + f y - f.defectBound ≤ f (x * y) := by
  linarith [(abs_le.mp (f.defect_le x y)).1]

theorem mul_le_add_add_defect (x y : G) : f (x * y) ≤ f x + f y + f.defectBound := by
  linarith [(abs_le.mp (f.defect_le x y)).2]

theorem abs_mul_le (x y : G) : |f (x * y)| ≤ |f x| + |f y| + f.defectBound := by
  have h := abs_add_le (f (x * y) - f x - f y) (f x + f y)
  rw [show f (x * y) - f x - f y + (f x + f y) = f (x * y) by ring] at h
  linarith [f.defect_le x y, abs_add_le (f x) (f y)]

theorem abs_conj_sub_le (h : Antisymmetric f) (x g : G) :
    |f (g * x * g⁻¹) - f x| ≤ 2 * f.defectBound := by
  have h₁ := abs_le.mp (f.defect_le g x)
  have h₂ := abs_le.mp (f.defect_le (g * x) g⁻¹)
  rw [h g] at h₂
  exact abs_le.mpr ⟨by linarith [h₁.1, h₂.1], by linarith [h₁.2, h₂.2]⟩

/-- Homogeneous quasimorphisms are constant on conjugacy classes. -/
theorem map_conj (h : Homogeneous f) (x g : G) : f (g * x * g⁻¹) = f x := by
  have bound (k : ℕ) : (k : ℝ) * |f (g * x * g⁻¹) - f x| ≤ 2 * f.defectBound := by
    have e := f.abs_conj_sub_le h.antisymmetric (x ^ k) g
    rw [← conj_pow, h.map_pow, h.map_pow, ← mul_sub, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg k)] at e
    exact e
  by_contra hne
  have hpos := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * f.defectBound / |f (g * x * g⁻¹) - f x|)
  exact (not_lt_of_ge (bound k)) ((div_lt_iff₀ hpos).mp hk)

private theorem prod_cons_lower (μ : ℝ) (x : G) (xs : List G)
    (hx : μ ≤ f x) (ht : ∀ y ∈ xs, μ ≤ f y) :
    ((xs.length : ℝ) + 1) * μ - (xs.length : ℝ) * f.defectBound ≤ f (x :: xs).prod := by
  induction xs generalizing x with
  | nil => simpa using hx
  | cons y ys ih =>
    have htail := ih y (ht y (by simp)) (fun z hz => ht z (List.mem_cons_of_mem y hz))
    have hstep := f.add_sub_defect_le x (y :: ys).prod
    simp only [List.length_cons, Nat.cast_succ, List.prod_cons (a := x)] at ⊢
    linarith

/-- A nonempty product of elements of value at least `μ` has the stated lower bound.
Conjugates can be used as factors by `map_conj`. -/
theorem le_prod_of_forall_le {μ : ℝ} {xs : List G} (hne : xs ≠ [])
    (hx : ∀ x ∈ xs, μ ≤ f x) :
    (xs.length : ℝ) * μ - ((xs.length : ℝ) - 1) * f.defectBound ≤ f xs.prod := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    simpa only [List.length_cons, Nat.cast_succ, add_sub_cancel_right] using
      f.prod_cons_lower μ x xs (hx x (by simp)) (fun y hy => hx y (List.mem_cons_of_mem x hy))

private theorem prod_cons_abs (γ : ℝ) (x : G) (xs : List G)
    (hx : |f x| ≤ γ) (ht : ∀ y ∈ xs, |f y| ≤ γ) :
    |f (x :: xs).prod| ≤ ((xs.length : ℝ) + 1) * γ + (xs.length : ℝ) * f.defectBound := by
  induction xs generalizing x with
  | nil => simpa using hx
  | cons y ys ih =>
    have htail := ih y (ht y (by simp)) (fun z hz => ht z (List.mem_cons_of_mem y hz))
    have hstep := f.abs_mul_le x (y :: ys).prod
    simp only [List.length_cons, Nat.cast_succ, List.prod_cons (a := x)] at ⊢
    linarith

/-- A nonempty product has bounded absolute value if the factors do. -/
theorem abs_prod_le_of_forall_abs_le {γ : ℝ} {xs : List G} (hne : xs ≠ [])
    (hx : ∀ x ∈ xs, |f x| ≤ γ) :
    |f xs.prod| ≤ (xs.length : ℝ) * γ + ((xs.length : ℝ) - 1) * f.defectBound := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    simpa only [List.length_cons, Nat.cast_succ, add_sub_cancel_right] using
      f.prod_cons_abs γ x xs (hx x (by simp)) (fun y hy => hx y (List.mem_cons_of_mem x hy))

end Quasimorphism

end Undec
