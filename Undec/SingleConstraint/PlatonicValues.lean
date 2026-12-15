module

public import Undec.Statement.Defs

/-! The alternating five-value tensors and the moments of their unary factors. -/

@[expose] public section

namespace Undec.SingleConstraint

open scoped Classical BigOperators

/-- The factor at an even-numbered port of the alternating tensor. -/
noncomputable def unaryU : Fin 5 → Qbar := ![1, -1, 0, 0, 0]

/-- The factor at an odd-numbered port of the alternating tensor. -/
noncomputable def unaryS (ω : Qbar) : Fin 5 → Qbar := ![0, 0, 1, ω, ω ^ 2]

/-- The rank-one constraint with `m` alternating pairs of legs. -/
noncomputable def alternatingTile (ω : Qbar) (m : ℕ) : Signature Qbar 5 :=
  ⟨2 * m, fun a => ∏ i, if i.val % 2 = 0 then unaryU (a i) else unaryS ω (a i)⟩

@[simp] theorem alternatingTile_six (ω : Qbar) : alternatingTile ω 6 = tileSix ω := rfl

/-- The tensor is nonzero, as seen by assigning `0` to the even ports and `2` to the odd ports. -/
theorem alternatingTile_nonzero (ω : Qbar) (m : ℕ) : (alternatingTile ω m).table ≠ 0 := by
  intro h
  let state : Fin (2 * m) → Fin 5 := fun i => if i.val % 2 = 0 then 0 else 2
  have hvalue : (alternatingTile ω m).table state = 1 := by
    change (∏ i : Fin (2 * m), if i.val % 2 = 0 then unaryU (state i) else unaryS ω (state i)) = 1
    apply Finset.prod_eq_one
    intro i _
    by_cases hi : i.val % 2 = 0 <;> simp [state, hi, unaryU, unaryS]
  rw [h] at hvalue
  exact zero_ne_one hvalue

/-- The factor contributed by a variable meeting `i` even and `j` odd ports. -/
noncomputable def mixedMoment (ω : Qbar) (i j : ℕ) : Qbar :=
  ∑ value : Fin 5, unaryU value ^ i * unaryS ω value ^ j

theorem mixedMoment_disjoint (ω : Qbar) {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    mixedMoment ω i j = 0 := by
  simp [mixedMoment, Fin.sum_univ_five, unaryU, unaryS, zero_pow hi.ne', zero_pow hj.ne']

theorem mixedMoment_u (ω : Qbar) {i : ℕ} (hi : 0 < i) :
    mixedMoment ω i 0 = if Even i then 2 else 0 := by
  have formula : mixedMoment ω i 0 = 1 + (-1) ^ i := by
    simp [mixedMoment, Fin.sum_univ_five, unaryU, zero_pow hi.ne']
  rcases Nat.even_or_odd i with he | ho
  · norm_num [formula, he, he.neg_one_pow]
  · simp [formula, Nat.not_even_iff_odd.mpr ho, ho.neg_one_pow]

theorem mixedMoment_s {ω : Qbar} (hω : IsPrimitiveRoot ω 3) {j : ℕ} (hj : 0 < j) :
    mixedMoment ω 0 j = if 3 ∣ j then 3 else 0 := by
  have formula : mixedMoment ω 0 j = 1 + ω ^ j + (ω ^ j) ^ 2 := by
    simp only [mixedMoment, Fin.sum_univ_five, pow_zero, one_mul]
    simp [unaryS, zero_pow hj.ne', ← pow_mul, Nat.mul_comm 2 j]
  rw [formula]
  by_cases hdvd : 3 ∣ j
  · rw [ite_eq_left hdvd, (hω.pow_eq_one_iff_dvd j).mpr hdvd]
    norm_num
  · rw [ite_eq_right hdvd]
    have hne : ω ^ j ≠ 1 := fun h => hdvd ((hω.pow_eq_one_iff_dvd j).mp h)
    have hcube : (ω ^ j) ^ 3 = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, hω.pow_eq_one, one_pow]
    apply (mul_eq_zero.mp (show (ω ^ j - 1) * (1 + ω ^ j + (ω ^ j) ^ 2) = 0 by
      calc
        _ = (ω ^ j) ^ 3 - 1 := by ring
        _ = _ := by rw [hcube, sub_self])).resolve_left (sub_ne_zero.mpr hne)

/-- A positive-degree variable of nonzero weight either meets at least two `u`-legs or
at least three `s`-legs, with all its legs of the same kind. -/
theorem mixedMoment_nonzero_arity {ω : Qbar} (hω : IsPrimitiveRoot ω 3) {i j : ℕ}
    (hdeg : 0 < i + j) (hne : mixedMoment ω i j ≠ 0) :
    (2 ≤ i ∧ j = 0) ∨ (i = 0 ∧ 3 ≤ j) := by
  by_cases hi : i = 0
  · have hj : 0 < j := by omega
    subst i
    rw [mixedMoment_s hω hj] at hne
    have hdvd : 3 ∣ j := by by_contra h; simp [h] at hne
    exact Or.inr ⟨rfl, Nat.le_of_dvd hj hdvd⟩
  · have hj : j = 0 := by
      by_contra positive
      exact hne (mixedMoment_disjoint ω (Nat.pos_of_ne_zero hi) (Nat.pos_of_ne_zero positive))
    subst j
    rw [mixedMoment_u ω (Nat.pos_of_ne_zero hi)] at hne
    have he : Even i := by by_contra h; simp [h] at hne
    obtain ⟨k, hk⟩ := he
    exact Or.inl ⟨by omega, rfl⟩

private def signedCubePower (ω x : Qbar) : Prop :=
  x = 0 ∨ ∃ n : ℕ, x = ω ^ n ∨ x = -(ω ^ n)

private theorem signedCubePower_mul {ω x y : Qbar}
    (hx : signedCubePower ω x) (hy : signedCubePower ω y) : signedCubePower ω (x * y) := by
  rcases hx with rfl | ⟨n, hx⟩
  · exact Or.inl (zero_mul y)
  rcases hy with rfl | ⟨m, hy⟩
  · exact Or.inl (mul_zero x)
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    exact Or.inr ⟨n + m, by simp [pow_add]⟩

private theorem signedCubePower_prod {α : Type} (s : Finset α) {ω : Qbar} (f : α → Qbar)
    (hf : ∀ i ∈ s, signedCubePower ω (f i)) : signedCubePower ω (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => exact Or.inr ⟨0, by simp⟩
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact signedCubePower_mul (hf a (Finset.mem_insert_self _ _))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- The alternating tensor takes only the seven entries of the five-value setting. -/
theorem alternatingTile_entries {ω : Qbar} (hω : IsPrimitiveRoot ω 3) (m : ℕ)
    (a : Fin (2 * m) → Fin 5) : (alternatingTile ω m).table a ∈
      ({0, 1, -1, ω, -ω, ω ^ 2, -(ω ^ 2)} : Set Qbar) := by
  have hentry : signedCubePower ω ((alternatingTile ω m).table a) := by
    change signedCubePower ω
      (∏ i : Fin (2 * m), if i.val % 2 = 0 then unaryU (a i) else unaryS ω (a i))
    apply signedCubePower_prod
    intro i _
    split_ifs
    · generalize a i = x
      fin_cases x
      · exact Or.inr ⟨0, Or.inl (by simp [unaryU])⟩
      · exact Or.inr ⟨0, Or.inr (by simp [unaryU])⟩
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
    · generalize a i = x
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨0, Or.inl (by simp [unaryS])⟩
      · exact Or.inr ⟨1, Or.inl (by simp [unaryS])⟩
      · exact Or.inr ⟨2, Or.inl rfl⟩
  rcases hentry with h | ⟨n, h | h⟩
  · simp [h]
  all_goals
    have hmod : ω ^ n = ω ^ (n % 3) := by
      conv_lhs => rw [← Nat.mod_add_div n 3]
      rw [pow_add, pow_mul, hω.pow_eq_one, one_pow, mul_one]
    have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hr with hr | hr | hr <;> simp [h, hmod, hr]

end Undec.SingleConstraint
