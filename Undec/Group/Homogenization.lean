module

public import Undec.Group.Quasimorphism
public import Mathlib.Analysis.Subadditive

/-! Homogenization and its defect bound. -/

@[expose] public section

namespace Undec.Quasimorphism

open Filter
open scoped Topology commutatorElement

variable {G : Type*} [Group G] (f : Quasimorphism G)

private theorem abs_pow_sub_mul_le (h : Antisymmetric f) (g : G) (n : ℕ) :
    |f (g ^ n) - (n : ℝ) * f g| ≤ (n : ℝ) * f.defectBound := by
  induction n with
  | zero => simp [h.map_one]
  | succ n ih =>
    have step := abs_le.mp (f.defect_le (g ^ n) g)
    have prev := abs_le.mp ih
    rw [pow_succ, Nat.cast_succ, abs_le]
    exact ⟨by linarith [step.1, prev.1], by linarith [step.2, prev.2]⟩

private theorem subadditive_power (g : G) :
    Subadditive (fun n : ℕ => f (g ^ n) + f.defectBound) := by
  intro m n
  simp only [pow_add]
  linarith [f.mul_le_add_add_defect (g ^ m) (g ^ n)]

/-- The value given by the limit along positive powers. -/
protected noncomputable def homogeneousValue (g : G) : ℝ :=
  (show Subadditive (fun n : ℕ => f (g ^ n) + f.defectBound) from
    by exact f.subadditive_power g).lim

private theorem lower_power_quotient (h : Antisymmetric f) (g : G) {n : ℕ} (hn : n ≠ 0) :
    f g - f.defectBound ≤ f (g ^ n) / (n : ℝ) := by
  apply (le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr
  linarith [(abs_le.mp (f.abs_pow_sub_mul_le h g n)).1]

private theorem bddBelow_power (h : Antisymmetric f) (g : G) :
    BddBelow (Set.range fun n : ℕ => (f (g ^ n) + f.defectBound) / (n : ℝ)) := by
  refine ⟨min 0 (f g - f.defectBound), ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : n = 0
  · simp [hn]
  · apply (min_le_right _ _).trans ((f.lower_power_quotient h g hn).trans _)
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right f.defectBound_nonneg)
      (Nat.cast_nonneg n)

private theorem tendsto_homogeneousValue (h : Antisymmetric f) (g : G) :
    Tendsto (fun n : ℕ => f (g ^ n) / (n : ℝ)) atTop (𝓝 (f.homogeneousValue g)) := by
  have full := (f.subadditive_power g).tendsto_lim (f.bddBelow_power h g)
  have shift : Tendsto (fun n : ℕ => f.defectBound / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [add_div, add_sub_cancel_right, sub_zero, Quasimorphism.homogeneousValue]
    using full.sub shift

private theorem abs_homogeneousValue_sub_le (h : Antisymmetric f) (g : G) :
    |f.homogeneousValue g - f g| ≤ f.defectBound := by
  have lower := ge_of_tendsto (f.tendsto_homogeneousValue h g)
    ((eventually_ne_atTop 0).mono (fun n hn => f.lower_power_quotient h g hn))
  have upper := (f.subadditive_power g).lim_le_div (f.bddBelow_power h g) one_ne_zero
  change f.homogeneousValue g ≤ (f (g ^ 1) + f.defectBound) / (1 : ℕ) at upper
  simp only [pow_one, Nat.cast_one, div_one] at upper
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem homogeneousValue_one (h : Antisymmetric f) :
    f.homogeneousValue 1 = 0 := by
  have zeroLimit : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have hlimit := f.tendsto_homogeneousValue h (1 : G)
  simp only [one_pow, h.map_one, zero_div] at hlimit
  exact tendsto_nhds_unique hlimit zeroLimit

private theorem homogeneousValue_pow (h : Antisymmetric f) (g : G) (k : ℕ) :
    f.homogeneousValue (g ^ k) = (k : ℝ) * f.homogeneousValue g := by
  by_cases hk : k = 0
  · simp [hk, f.homogeneousValue_one h]
  have hsubseq : Tendsto (fun n : ℕ => k * n) atTop atTop :=
    tendsto_atTop_mono
      (fun n => by simpa using Nat.mul_le_mul_right n (Nat.pos_of_ne_zero hk)) tendsto_id
  have hlimit := ((f.tendsto_homogeneousValue h g).comp hsubseq).const_mul (k : ℝ)
  have eqv (n : ℕ) :
      (k : ℝ) * ((fun m : ℕ => f (g ^ m) / (m : ℝ)) ∘ fun m : ℕ => k * m) n =
        f ((g ^ k) ^ n) / (n : ℝ) := by
    by_cases hn : n = 0
    · simp [hn]
    simp only [Function.comp_apply, ← pow_mul, Nat.cast_mul]
    field_simp
  exact tendsto_nhds_unique (f.tendsto_homogeneousValue h (g ^ k)) (hlimit.congr eqv)

private theorem homogeneousValue_inv (h : Antisymmetric f) (g : G) :
    f.homogeneousValue g⁻¹ = -f.homogeneousValue g := by
  have hlimit := (f.tendsto_homogeneousValue h g).neg
  have eqv (n : ℕ) : -(f (g ^ n) / (n : ℝ)) = f (g⁻¹ ^ n) / (n : ℝ) := by
    rw [inv_pow, h (g ^ n), neg_div]
  exact tendsto_nhds_unique (f.tendsto_homogeneousValue h g⁻¹) (hlimit.congr eqv)

private theorem homogeneous_homogeneousValue (h : Antisymmetric f) :
    Homogeneous f.homogeneousValue := by
  intro g k
  cases k with
  | ofNat k =>
    change f.homogeneousValue (g ^ (k : ℤ)) = ((k : ℤ) : ℝ) * f.homogeneousValue g
    rw [zpow_natCast, Int.cast_natCast]
    exact f.homogeneousValue_pow h g k
  | negSucc k =>
    rw [zpow_negSucc, f.homogeneousValue_inv h, f.homogeneousValue_pow h]
    push_cast
    ring

private theorem homogeneousValue_defect_le_four (h : Antisymmetric f) (x y : G) :
    |f.homogeneousValue (x * y) - f.homogeneousValue x - f.homogeneousValue y| ≤
      4 * f.defectBound := by
  have hxy := abs_le.mp (f.defect_le x y)
  have h₁ := abs_le.mp (f.abs_homogeneousValue_sub_le h x)
  have h₂ := abs_le.mp (f.abs_homogeneousValue_sub_le h y)
  have h₃ := abs_le.mp (f.abs_homogeneousValue_sub_le h (x * y))
  exact abs_le.mpr ⟨by linarith [hxy.1, h₁.2, h₂.2, h₃.1],
    by linarith [hxy.2, h₁.1, h₂.1, h₃.2]⟩

private theorem abs_commutator_le (h : Antisymmetric f) (x y : G) :
    |f ⁅x, y⁆| ≤ 3 * f.defectBound := by
  have h₁ := abs_le.mp (f.defect_le x y)
  have h₂ := abs_le.mp (f.defect_le (x * y) x⁻¹)
  have h₃ := abs_le.mp (f.defect_le (x * y * x⁻¹) y⁻¹)
  rw [h x] at h₂
  rw [h y] at h₃
  rw [commutatorElement_def, abs_le]
  exact ⟨by linarith [h₁.1, h₂.1, h₃.1], by linarith [h₁.2, h₂.2, h₃.2]⟩

private def powerError (x y : G) (n : ℕ) : G :=
  x ^ n * y ^ n * ((x * y) ^ n)⁻¹

private theorem powerError_add_two (x y : G) (n : ℕ) :
    powerError x y (n + 2) =
      x ^ 2 * powerError x y n * (x ^ 2)⁻¹ *
        (x * ⁅x * (x * y) ^ n, x⁻¹ * (x * y) * x⁻¹⁆ * x⁻¹) := by
  have hmiddle : (x * y) ^ (n + 2) = (x * y) * (x * y) ^ n * (x * y) := by
    rw [pow_succ, pow_succ']
  unfold powerError
  rw [hmiddle]
  generalize (x * y) ^ n = z
  simp only [pow_succ, commutatorElement_def]
  group

/-- The error at an even exponent is a product of half as many commutators.
The induction carries an arbitrary conjugating element. -/
private theorem exists_commutators_powerError_even (x y : G) (n : ℕ) (g : G) :
    ∃ pairs : List (G × G), pairs.length = n ∧
      (pairs.map fun pair => ⁅pair.1, pair.2⁆).prod = g * powerError x y (2 * n) * g⁻¹ := by
  induction n generalizing g with
  | zero => exact ⟨[], rfl, by simp [powerError]⟩
  | succ n ih =>
    obtain ⟨pairs, hlen, hprod⟩ := ih (g * x ^ 2)
    let a := x * (x * y) ^ (2 * n)
    let b := x⁻¹ * (x * y) * x⁻¹
    refine ⟨pairs ++ [(g * x * a * (g * x)⁻¹, g * x * b * (g * x)⁻¹)],
      by simp [hlen], ?_⟩
    simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
    rw [hprod, ← conjugate_commutatorElement, show 2 * (n + 1) = 2 * n + 2 by omega,
      powerError_add_two]
    change (g * x ^ 2 * powerError x y (2 * n) * (g * x ^ 2)⁻¹) *
      (g * x * ⁅a, b⁆ * (g * x)⁻¹) =
        g * (x ^ 2 * powerError x y (2 * n) * (x ^ 2)⁻¹ * (x * ⁅a, b⁆ * x⁻¹)) * g⁻¹
    group

private theorem abs_homogeneousValue_powerError_even (h : Antisymmetric f)
    (x y : G) {n : ℕ} (hn : 0 < n) :
    |f.homogeneousValue (powerError x y (2 * n))| ≤ 4 * (n : ℝ) * f.defectBound := by
  obtain ⟨pairs, hlen, hpairs⟩ := exists_commutators_powerError_even x y n 1
  simp only [one_mul, inv_one, mul_one] at hpairs
  let factors := pairs.map fun pair => ⁅pair.1, pair.2⁆
  have hlength : factors.length = n := by simp [factors, hlen]
  have hnonempty : factors ≠ [] := by
    intro hempty
    rw [hempty, List.length_nil] at hlength
    omega
  have hproduct := f.abs_prod_le_of_forall_abs_le hnonempty
    (γ := 3 * f.defectBound) (fun u hu => by
      obtain ⟨⟨a, b⟩, _, rfl⟩ := List.mem_map.mp hu
      exact f.abs_commutator_le h a b)
  change factors.prod = _ at hpairs
  rw [hpairs, hlength] at hproduct
  have hclose := abs_le.mp (f.abs_homogeneousValue_sub_le h (powerError x y (2 * n)))
  have horiginal := abs_le.mp hproduct
  exact abs_le.mpr ⟨by linarith [hclose.1, horiginal.1], by linarith [hclose.2, horiginal.2]⟩

private theorem homogeneousValue_defect_le_two (h : Antisymmetric f) (x y : G) :
    |f.homogeneousValue (x * y) - f.homogeneousValue x - f.homogeneousValue y| ≤
      2 * f.defectBound := by
  let q : Quasimorphism G :=
    ⟨f.homogeneousValue, 4 * f.defectBound, mul_nonneg (by norm_num) f.defectBound_nonneg,
      f.homogeneousValue_defect_le_four h⟩
  have hq : Homogeneous q := f.homogeneous_homogeneousValue h
  have herror (n : ℕ) :
      |q (powerError x y n) - (n : ℝ) * (q x + q y - q (x * y))| ≤
        2 * q.defectBound := by
    have hstep₁ := abs_le.mp (q.defect_le (x ^ n) (y ^ n))
    have hstep₂ := abs_le.mp (q.defect_le (x ^ n * y ^ n) (((x * y) ^ n)⁻¹))
    rw [hq.map_pow, hq.map_pow] at hstep₁
    rw [hq.antisymmetric, hq.map_pow] at hstep₂
    rw [powerError, abs_le]
    exact ⟨by linarith [hstep₁.1, hstep₂.1], by linarith [hstep₁.2, hstep₂.2]⟩
  let difference := q x + q y - q (x * y)
  have hscaled (n : ℕ) (hn : 0 < n) :
      2 * (n : ℝ) * |difference| ≤ 4 * (n : ℝ) * f.defectBound + 2 * q.defectBound := by
    have heven : |q (powerError x y (2 * n))| ≤ 4 * (n : ℝ) * f.defectBound :=
      f.abs_homogeneousValue_powerError_even h x y hn
    have hd := abs_sub_le ((2 * n : ℕ) * difference) (q (powerError x y (2 * n))) 0
    rw [sub_zero, sub_zero, abs_sub_comm _ (q (powerError x y (2 * n)))] at hd
    have hs := herror (2 * n)
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hd hs
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * (n : ℝ) by positivity)] at hd
    linarith
  have hbound : |difference| ≤ 2 * f.defectBound := by
    by_contra! hlt
    have hpos : 0 < 2 * (|difference| - 2 * f.defectBound) := by linarith
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * q.defectBound / (2 * (|difference| - 2 * f.defectBound)))
    have hk' : 2 * q.defectBound < ((k + 1 : ℕ) : ℝ) *
        (2 * (|difference| - 2 * f.defectBound)) :=
      (div_lt_iff₀ hpos).mp (hk.trans (by simp))
    linarith [hscaled (k + 1) (Nat.succ_pos k)]
  have hneg : f.homogeneousValue (x * y) - f.homogeneousValue x - f.homogeneousValue y =
      -difference := by
    change q (x * y) - q x - q y = -(q x + q y - q (x * y))
    ring
  simpa only [hneg, abs_neg] using hbound

/-- The homogenization of an antisymmetric quasimorphism has defect at most twice the
given bound. -/
noncomputable def homogenize (h : Antisymmetric f) : Quasimorphism G :=
  ⟨f.homogeneousValue, 2 * f.defectBound, mul_nonneg (by norm_num) f.defectBound_nonneg,
    by exact f.homogeneousValue_defect_le_two h⟩

@[simp] theorem homogenize_defectBound (h : Antisymmetric f) :
    (f.homogenize h).defectBound = 2 * f.defectBound :=
  rfl

theorem homogenize_homogeneous (h : Antisymmetric f) : Homogeneous (f.homogenize h) :=
  f.homogeneous_homogeneousValue h

theorem tendsto_homogenize (h : Antisymmetric f) (g : G) :
    Tendsto (fun n : ℕ => f (g ^ n) / (n : ℝ)) atTop (𝓝 (f.homogenize h g)) :=
  f.tendsto_homogeneousValue h g

theorem abs_homogenize_sub_le (h : Antisymmetric f) (g : G) :
    |f.homogenize h g - f g| ≤ f.defectBound :=
  f.abs_homogeneousValue_sub_le h g

end Undec.Quasimorphism
