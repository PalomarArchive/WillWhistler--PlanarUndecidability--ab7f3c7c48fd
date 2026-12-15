module

public import Undec.Network.ChargeRationalization

/-! The finite tests for a real or rational charge assignment. -/

@[expose] public section

namespace Undec

variable {q k : ℕ} {A : Type} [AddMonoid A]

/-- The sum of the charges of the letters in a configuration. -/
def chargeTotal (c : Fin q → A) (a : Fin k → Fin q) : A :=
  ((List.ofFn a).map c).sum

theorem chargeTotal_map {B : Type} [AddMonoid B] (f : A →+ B) (c : Fin q → A) (a : Fin k → Fin q) :
    chargeTotal (f ∘ c) a = f (chargeTotal c a) := by
  rw [chargeTotal, chargeTotal, map_list_sum, List.map_map]

namespace Palette

variable {p : Palette Qbar q} {selected : ℕ → Bool} {Γ : Type}

/-- The finite conditions that test a charge assignment in a fixed basis. -/
structure ChargeTests (p : Palette Qbar q) (selected : ℕ → Bool) (L : Lettering q Γ)
    {A : Type} [AddMonoid A] [LT A] (c : Fin q → A) : Prop where
  constraint : ∀ i : Fin p.left.length, ∀ a, L.coefficient (p.left.get i) a ≠ 0 →
    if selected i.val then 0 < chargeTotal c a else chargeTotal c a = 0
  structural : ∀ i : Fin p.right.length, ∀ a, (p.right.get i).onLetters (fun j => L.letter (a j)) ≠ 0 →
    chargeTotal c a = 0
  equality : p.equalities = true → ∀ k : Fin 3, ∀ a,
    (equality Qbar q (k.val + 1)).onLetters (fun j => L.letter (a j)) ≠ 0 → chargeTotal c a = 0

private theorem toAdd_prod (word : List (Multiplicative ℝ)) : word.prod.toAdd = (word.map Multiplicative.toAdd).sum := by
  induction word with
  | nil => rfl
  | cons a word ih => exact congrArg (a.toAdd + ·) ih

private theorem toAdd_reading (L : Lettering q (Multiplicative ℝ)) (a : Fin k → Fin q) :
    (L.constraintReading a).toAdd = chargeTotal (Multiplicative.toAdd ∘ L.deg) a := by
  rw [Lettering.constraintReading, toAdd_prod, chargeTotal, List.map_ofFn, List.map_ofFn]
  rfl

private theorem readsTrivially_iff_total (L : Lettering q (Multiplicative ℝ)) (S : Signature Qbar q) :
    L.ReadsTrivially S ↔ ∀ a, S.onLetters (fun j => L.letter (a j)) ≠ 0 →
      chargeTotal (Multiplicative.toAdd ∘ L.deg) a = 0 := by
  have invert (a : Fin S.arity → Fin q) :
      (List.ofFn fun j => (L.deg (a j))⁻¹).prod = 1 ↔ chargeTotal (Multiplicative.toAdd ∘ L.deg) a = 0 := by
    change (List.ofFn fun j => (L.deg (a j))⁻¹).prod.toAdd = 0 ↔ _
    rw [toAdd_prod, List.map_ofFn]
    change (List.ofFn (Neg.neg ∘ ((Multiplicative.toAdd ∘ L.deg) ∘ a))).sum = 0 ↔ _
    rw [← List.map_ofFn, ← List.sum_neg, neg_eq_zero, chargeTotal, List.map_ofFn]
  exact forall_congr' fun a => imp_congr_right fun _ => invert a

theorem ChargeSystem.finiteTests {L : Lettering q (Multiplicative ℝ)} (system : p.ChargeSystem selected L) :
    p.ChargeTests selected L (Multiplicative.toAdd ∘ L.deg) := by
  constructor
  · intro i a support
    have h := system.constraint i a support
    cases active : selected i.val
    · simp only [active, Bool.false_eq_true, ite_false] at h ⊢
      exact (toAdd_reading L a).symm.trans (congrArg Multiplicative.toAdd h)
    · simpa only [active, ite_true, toAdd_reading] using h
  · intro i
    exact (readsTrivially_iff_total _ _).mp (system.structural _ (List.get_mem _ i))
  · intro mode k
    exact (readsTrivially_iff_total _ _).mp (system.equalities mode _ (by omega))

theorem ChargeTests.chargeSystem {L : Lettering q Γ} {c : Fin q → ℝ} (tests : p.ChargeTests selected L c) :
    p.ChargeSystem selected (L.withDegrees (Multiplicative.ofAdd ∘ c)) := by
  let C := L.withDegrees (Multiplicative.ofAdd ∘ c)
  have structural (S : Signature Qbar q) (h : ∀ a, S.onLetters (fun j => L.letter (a j)) ≠ 0 →
      chargeTotal c a = 0) : C.ReadsTrivially S :=
    (readsTrivially_iff_total C S).mpr h
  constructor
  · intro i a support
    have h := tests.constraint i a support
    have reading : (C.constraintReading a).toAdd = chargeTotal c a := toAdd_reading C a
    cases active : selected i.val
    · simp only [active, Bool.false_eq_true, ite_false] at h ⊢
      exact Multiplicative.toAdd.injective (reading.trans h)
    · simp only [active, ite_true] at h ⊢
      change 0 < (C.constraintReading a).toAdd
      exact reading.symm ▸ h
  · intro S mem
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp mem
    exact structural _ (tests.structural i)
  · intro mode
    exact C.grades_csp_of_one_two_three (structural _ (tests.equality mode 0))
      (structural _ (tests.equality mode 1)) (structural _ (tests.equality mode 2))

theorem ChargeTests.map_charges {A B : Type} [AddMonoid A] [Preorder A] [AddMonoid B] [Preorder B]
    {L : Lettering q Γ} {c : Fin q → A} (tests : p.ChargeTests selected L c)
    (f : A →+ B) (strict : StrictMono f) : p.ChargeTests selected L (f ∘ c) := by
  constructor
  · intro i a support
    rw [chargeTotal_map]
    have h := tests.constraint i a support
    cases active : selected i.val
    · simp only [active, Bool.false_eq_true, ite_false] at h ⊢
      rw [h, map_zero]
    · simp only [active, ite_true] at h ⊢
      simpa only [map_zero] using strict h
  · intro i a support
    rw [chargeTotal_map, tests.structural i a support, map_zero]
  · intro mode k a support
    rw [chargeTotal_map, tests.equality mode k a support, map_zero]

theorem ChargeTests.exists_rational {L : Lettering q Γ} {c : Fin q → ℝ}
    (tests : p.ChargeTests selected L c) : ∃ r : Fin q → ℚ, p.ChargeTests selected L r := by
  let I := Σ i : Fin p.left.length, Fin (p.left.get i).arity → Fin q
  let J := Σ i : Fin p.right.length, Fin (p.right.get i).arity → Fin q
  let E := Σ k : Fin 3, Fin (k.val + 1) → Fin q
  let C := I ⊕ J ⊕ E
  let valid : C → Prop
    | .inl ⟨i, a⟩ => L.coefficient (p.left.get i) a ≠ 0
    | .inr (.inl ⟨i, a⟩) => (p.right.get i).onLetters (fun j => L.letter (a j)) ≠ 0
    | .inr (.inr ⟨k, a⟩) => p.equalities = true ∧
        (Undec.equality Qbar q (k.val + 1)).onLetters (fun j => L.letter (a j)) ≠ 0
  let words : C → List (Fin q)
    | .inl ⟨_, a⟩ => List.ofFn a
    | .inr (.inl ⟨_, a⟩) => List.ofFn a
    | .inr (.inr ⟨_, a⟩) => List.ofFn a
  let positive : C → Bool
    | .inl ⟨i, _⟩ => selected i.val
    | .inr _ => false
  have constraints : ∀ j : {j // valid j}, if positive j.val then 0 < ((words j.val).map c).sum
      else ((words j.val).map c).sum = 0 := by
    rintro ⟨(⟨i, a⟩ | ⟨i, a⟩ | ⟨k, a⟩), support⟩
    · exact tests.constraint i a support
    · exact tests.structural i a support
    · exact tests.equality support.1 k a support.2
  obtain ⟨r, check⟩ := exists_rational_charges (fun j : {j // valid j} => words j.val)
    (fun j : {j // valid j} => positive j.val) c constraints
  exact ⟨r, fun i a support => check ⟨.inl ⟨i, a⟩, support⟩,
    fun i a support => check ⟨.inr (.inl ⟨i, a⟩), support⟩,
    fun mode k a support => check ⟨.inr (.inr ⟨k, a⟩), mode, support⟩⟩

/-- Real charges exist exactly when the finite tests admit rational charges. -/
theorem hasCharges_iff_rational : p.HasCharges selected ↔
    ∃ (L : Lettering q (Multiplicative ℝ)) (c : Fin q → ℚ), p.ChargeTests selected L c := by
  constructor
  · rintro ⟨L, h⟩
    obtain ⟨c, hc⟩ := h.finiteTests.exists_rational
    exact ⟨L, c, hc⟩
  · rintro ⟨L, c, h⟩
    have strict : StrictMono (Rat.cast : ℚ → ℝ) := Rat.cast_strictMono
    exact ⟨_, (h.map_charges (Rat.castHom ℝ).toAddMonoidHom strict).chargeSystem⟩

open scoped BigOperators in
/-- A common positive denominator scales rational charges to integer charges. -/
theorem ChargeTests.exists_integer {L : Lettering q Γ} {c : Fin q → ℚ} (tests : p.ChargeTests selected L c) :
    ∃ z : Fin q → ℤ, p.ChargeTests selected L z := by
  classical
  let D := ∏ i : Fin q, (c i).den
  have Dpos : (0 : ℚ) < D := Nat.cast_pos.mpr (Finset.prod_pos fun i _ => (c i).den_pos)
  let z (i : Fin q) : ℤ := ((D / (c i).den : ℕ) : ℤ) * (c i).num
  have scale (i : Fin q) : (z i : ℚ) = (D : ℚ) * c i := by
    have divisor : (c i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have denominator : ((c i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c i).den_ne_zero
    change ((↑(D / (c i).den : ℕ) * (c i).num : ℤ) : ℚ) = (D : ℚ) * c i
    rw [Int.cast_mul, Int.cast_natCast]
    conv_rhs => rw [← (c i).num_div_den, ← mul_div_assoc]
    apply (eq_div_iff denominator).mpr
    rw [mul_right_comm, ← Nat.cast_mul, Nat.div_mul_cancel divisor]
  let hom : ℚ →+ ℚ := AddMonoidHom.mulLeft (D : ℚ)
  have scaled := tests.map_charges hom (fun _ _ h => mul_lt_mul_of_pos_left h Dpos)
  have charges {n : ℕ} (a : Fin n → Fin q) : ((chargeTotal z a : ℤ) : ℚ) = chargeTotal (hom ∘ c) a := by
    change (Int.castAddHom ℚ) (chargeTotal z a) = _
    rw [← chargeTotal_map (Int.castAddHom ℚ) z]
    exact congrArg (fun f : Fin q → ℚ => chargeTotal f a) (funext scale)
  refine ⟨z, ?_, ?_, ?_⟩
  · intro i a support
    have check := scaled.constraint i a support
    cases active : selected i.val
    · simp only [active, Bool.false_eq_true, ite_false, ← charges, Int.cast_eq_zero] at check ⊢
      exact check
    · simp only [active, ite_true, ← charges, Int.cast_pos] at check ⊢
      exact check
  · intro i a support
    simpa only [← charges, Int.cast_eq_zero] using scaled.structural i a support
  · intro mode k a support
    simpa only [← charges, Int.cast_eq_zero] using scaled.equality mode k a support

theorem hasCharges_iff_integer : p.HasCharges selected ↔
    ∃ (L : Lettering q (Multiplicative ℝ)) (c : Fin q → ℤ), p.ChargeTests selected L c := by
  rw [hasCharges_iff_rational]
  constructor
  · rintro ⟨L, c, tests⟩
    obtain ⟨z, hz⟩ := tests.exists_integer
    exact ⟨L, z, hz⟩
  · rintro ⟨L, z, tests⟩
    exact ⟨L, _, tests.map_charges (Int.castAddHom ℚ) Int.cast_strictMono⟩

end Palette

end Undec
