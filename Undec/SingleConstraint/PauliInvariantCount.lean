module

public import Undec.SingleConstraint.MatrixEntrySubstitution
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The dimension of homogeneous polynomials fixed by the Pauli generators.

The diagonal generator gives a parity condition on the bottom-row degree of
each monomial. The swap generator relates the coefficients in each row-swap
orbit. Choosing one coefficient per orbit bounds the dimension. -/

@[expose] public section

namespace Undec.SingleConstraint

open MvPolynomial
open scoped BigOperators Matrix

private abbrev Exponent (N : ℕ) :=
  ↥((Finset.univ : Finset (Fin 4)).finsuppAntidiag (2 * N))

private theorem exponent_total {N : ℕ} (e : Exponent N) :
    e.val 0 + e.val 1 + e.val 2 + e.val 3 = 2 * N := by
  simpa only [Fin.sum_univ_four, add_assoc] using
    (Finset.mem_finsuppAntidiag.mp e.property).1

private noncomputable def exponentOf {N : ℕ} (a b c d : ℕ)
    (total : a + b + c + d = 2 * N) : Exponent N :=
  ⟨Finsupp.equivFunOnFinite.symm ![a, b, c, d], Finset.mem_finsuppAntidiag.mpr
    ⟨by simpa [Fin.sum_univ_four, add_assoc] using total, by simp⟩⟩

@[simp] private theorem exponentOf_apply {N : ℕ} {a b c d : ℕ}
    (total : a + b + c + d = 2 * N) (i : Fin 4) :
    (exponentOf a b c d total).val i = ![a, b, c, d] i := by
  simp [exponentOf]

private theorem exponent_ext {N : ℕ} {e f : Exponent N}
    (h0 : e.val 0 = f.val 0) (h1 : e.val 1 = f.val 1)
    (h2 : e.val 2 = f.val 2) (h3 : e.val 3 = f.val 3) : e = f := by
  apply Subtype.ext
  ext i
  fin_cases i <;> assumption

private theorem card_exponent (N : ℕ) :
    Nat.card (Exponent N) = (2 * N + 3).choose 3 := by
  rw [Nat.card_eq_fintype_card]
  simp only [Exponent, Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_choose,
    Finset.card_univ, Fintype.card_fin]
  rw [show 4 + 2 * N - 1 = 2 * N + 3 by omega]
  exact Nat.choose_symm_add (a := 2 * N) (b := 3)

private def signAdmissible {N : ℕ} (e : Exponent N) : Prop :=
  (e.val 2 + e.val 3) % 2 = N % 2

private def rowOrdered {N : ℕ} (e : Exponent N) : Prop :=
  e.val 0 < e.val 2 ∨ e.val 0 = e.val 2 ∧ e.val 1 ≤ e.val 3

private noncomputable def swapRows {N : ℕ} (e : Exponent N) : Exponent N :=
  exponentOf (e.val 2) (e.val 3) (e.val 0) (e.val 1) (by have := exponent_total e; omega)

private theorem swapRows_involutive {N : ℕ} :
    Function.Involutive (swapRows (N := N)) := by
  intro e
  apply exponent_ext <;> simp [swapRows]

private theorem signAdmissible_swapRows {N : ℕ} (e : Exponent N) :
    signAdmissible (swapRows e) ↔ signAdmissible e := by
  simp [signAdmissible, swapRows]
  have := exponent_total e
  omega

private theorem rowOrdered_or_swapRows {N : ℕ} (e : Exponent N) :
    rowOrdered e ∨ rowOrdered (swapRows e) := by
  simp [rowOrdered, swapRows]
  omega

private theorem swapRows_fixed_of_rowOrdered {N : ℕ} (e : Exponent N)
    (h : rowOrdered e) (hs : rowOrdered (swapRows e)) : swapRows e = e := by
  simp [rowOrdered, swapRows] at h hs
  apply exponent_ext <;> simp [swapRows] <;> omega

/-! Pair consecutive decompositions of the sum in a column. An even sum
leaves just its last decomposition unpaired. -/
private def pairColumn (top bottom : ℕ) : ℕ × ℕ :=
  if top % 2 = 1 then (top - 1, bottom + 1)
  else if bottom = 0 then (top, bottom)
  else (top + 1, bottom - 1)

private theorem pairColumn_sum (top bottom : ℕ) :
    (pairColumn top bottom).1 + (pairColumn top bottom).2 = top + bottom := by
  unfold pairColumn
  split <;> [omega; split <;> omega]

private theorem pairColumn_fixed_iff (top bottom : ℕ) :
    pairColumn top bottom = (top, bottom) ↔ top % 2 = 0 ∧ bottom = 0 := by
  unfold pairColumn
  by_cases odd : top % 2 = 1
  · simp only [odd, ite_true, Prod.mk.injEq]
    omega
  · by_cases empty : bottom = 0
    · simp [odd, empty]
      omega
    · simp [odd, empty]

private theorem pairColumn_involutive (top bottom : ℕ) :
    pairColumn (pairColumn top bottom).1 (pairColumn top bottom).2 = (top, bottom) := by
  by_cases odd : top % 2 = 1
  · have even : (top - 1) % 2 ≠ 1 := by omega
    have up : top - 1 + 1 = top := by omega
    simp [pairColumn, odd, even, up]
  · by_cases empty : bottom = 0
    · simp [pairColumn, odd, empty]
    · have odd' : (top + 1) % 2 = 1 := by omega
      have up : bottom - 1 + 1 = bottom := by omega
      simp [pairColumn, odd, empty, odd', up]

private theorem pairColumn_bottom_parity (top bottom : ℕ)
    (changed : pairColumn top bottom ≠ (top, bottom)) :
    (pairColumn top bottom).2 % 2 ≠ bottom % 2 := by
  by_cases odd : top % 2 = 1
  · simp [pairColumn, odd]
    omega
  · by_cases empty : bottom = 0
    · exact (changed (by simp [pairColumn, odd, empty])).elim
    · simp [pairColumn, odd, empty]
      omega

private noncomputable def pairFirst {N : ℕ} (e : Exponent N) : Exponent N :=
  exponentOf (pairColumn (e.val 0) (e.val 2)).1 (e.val 1)
    (pairColumn (e.val 0) (e.val 2)).2 (e.val 3) (by
      have := pairColumn_sum (e.val 0) (e.val 2)
      have := exponent_total e
      omega)

private noncomputable def pairSecond {N : ℕ} (e : Exponent N) : Exponent N :=
  exponentOf (e.val 0) (pairColumn (e.val 1) (e.val 3)).1
    (e.val 2) (pairColumn (e.val 1) (e.val 3)).2 (by
      have := pairColumn_sum (e.val 1) (e.val 3)
      have := exponent_total e
      omega)

private theorem pairFirst_involutive {N : ℕ} :
    Function.Involutive (pairFirst (N := N)) := by
  intro e
  apply exponent_ext <;> simp [pairFirst, pairColumn_involutive]

private theorem pairSecond_involutive {N : ℕ} :
    Function.Involutive (pairSecond (N := N)) := by
  intro e
  apply exponent_ext <;> simp [pairSecond, pairColumn_involutive]

private theorem pairFirst_fixed_iff {N : ℕ} (e : Exponent N) :
    pairFirst e = e ↔ e.val 0 % 2 = 0 ∧ e.val 2 = 0 := by
  rw [← pairColumn_fixed_iff]
  constructor
  · intro h
    exact Prod.ext (by simpa [pairFirst] using congrArg (fun f : Exponent N => f.val 0) h)
      (by simpa [pairFirst] using congrArg (fun f : Exponent N => f.val 2) h)
  · intro h
    apply exponent_ext <;> simp [pairFirst, h]

private theorem pairSecond_fixed_iff {N : ℕ} (e : Exponent N) :
    pairSecond e = e ↔ e.val 1 % 2 = 0 ∧ e.val 3 = 0 := by
  rw [← pairColumn_fixed_iff]
  constructor
  · intro h
    exact Prod.ext (by simpa [pairSecond] using congrArg (fun f : Exponent N => f.val 1) h)
      (by simpa [pairSecond] using congrArg (fun f : Exponent N => f.val 3) h)
  · intro h
    apply exponent_ext <;> simp [pairSecond, h]

private noncomputable def flipParity {N : ℕ} (e : Exponent N) : Exponent N :=
  if pairFirst e = e then pairSecond e else pairFirst e

private theorem flipParity_involutive {N : ℕ} :
    Function.Involutive (flipParity (N := N)) := by
  intro e
  by_cases h : pairFirst e = e
  · have h' : pairFirst (pairSecond e) = pairSecond e := by
      rw [pairFirst_fixed_iff] at h ⊢
      simpa [pairSecond] using h
    simp [flipParity, h, h', pairSecond_involutive e]
  · have h' : pairFirst (pairFirst e) ≠ pairFirst e := by
      rw [pairFirst_involutive]
      exact Ne.symm h
    have inner : flipParity e = pairFirst e := by simp [flipParity, h]
    calc
      flipParity (flipParity e) = flipParity (pairFirst e) := congrArg flipParity inner
      _ = pairFirst (pairFirst e) := by simp [flipParity, h']
      _ = e := pairFirst_involutive e

private theorem flipParity_fixed {N : ℕ} (e : Exponent N) (h : flipParity e = e) :
    e.val 0 % 2 = 0 ∧ e.val 1 % 2 = 0 ∧ e.val 2 = 0 ∧ e.val 3 = 0 := by
  unfold flipParity at h
  split at h
  · rename_i hf
    rw [pairFirst_fixed_iff] at hf
    rw [pairSecond_fixed_iff] at h
    exact ⟨hf.1, h.1, hf.2, h.2⟩
  · contradiction

private theorem flipParity_fixed_of_signAdmissible {N : ℕ} (e : Exponent N)
    (h : signAdmissible e) (hf : signAdmissible (flipParity e)) : flipParity e = e := by
  by_cases first : pairFirst e = e
  · simp only [flipParity, first, ite_true] at hf ⊢
    by_contra changed
    have pairChanged : pairColumn (e.val 1) (e.val 3) ≠ (e.val 1, e.val 3) := by
      simpa [pairSecond_fixed_iff, pairColumn_fixed_iff] using changed
    have diff := pairColumn_bottom_parity _ _ pairChanged
    simp [signAdmissible, pairSecond] at h hf
    omega
  · simp only [flipParity, first, ite_false] at hf ⊢
    have pairChanged : pairColumn (e.val 0) (e.val 2) ≠ (e.val 0, e.val 2) := by
      simpa [pairFirst_fixed_iff, pairColumn_fixed_iff] using first
    have diff := pairColumn_bottom_parity _ _ pairChanged
    simp [signAdmissible, pairFirst] at h hf
    omega

private theorem card_fixed_flipParity (N : ℕ) :
    Nat.card {e : Exponent N // flipParity e = e} ≤ N + 1 := by
  let code (e : {e : Exponent N // flipParity e = e}) : Fin (N + 1) :=
    ⟨e.val.val 0 / 2, by
      have := exponent_total e.val
      omega⟩
  rw [← Nat.card_fin (n := N + 1)]
  apply Nat.card_le_card_of_injective code
  intro e f same
  have eFixed := flipParity_fixed e.val e.property
  have fFixed := flipParity_fixed f.val f.property
  have eTotal := exponent_total e.val
  have fTotal := exponent_total f.val
  have same' : e.val.val 0 / 2 = f.val.val 0 / 2 := congrArg Fin.val same
  apply Subtype.ext
  apply exponent_ext <;> omega

private abbrev SignExponent (N : ℕ) := {e : Exponent N // signAdmissible e}
private abbrev Representative (N : ℕ) := {e : SignExponent N // rowOrdered e.val}

private noncomputable def swapSignRows {N : ℕ} (e : SignExponent N) : SignExponent N :=
  ⟨swapRows e.val, (signAdmissible_swapRows e.val).2 e.property⟩

private theorem swapSignRows_injective {N : ℕ} :
    Function.Injective (swapSignRows (N := N)) := by
  intro e f h
  exact Subtype.ext (swapRows_involutive.injective (congrArg Subtype.val h))

private theorem card_fixed_swapSignRows (N : ℕ) :
    Nat.card {e : SignExponent N // swapSignRows e = e} ≤ N + 1 := by
  have eqs (e : {e : SignExponent N // swapSignRows e = e}) :
      e.val.val.val 2 = e.val.val.val 0 ∧ e.val.val.val 3 = e.val.val.val 1 := by
    have h : swapRows e.val.val = e.val.val := congrArg Subtype.val e.property
    exact ⟨by simpa [swapRows] using congrArg (fun f : Exponent N => f.val 0) h,
      by simpa [swapRows] using congrArg (fun f : Exponent N => f.val 1) h⟩
  let code (e : {e : SignExponent N // swapSignRows e = e}) : Fin (N + 1) :=
    ⟨e.val.val.val 0, by
      have := exponent_total e.val.val
      have := eqs e
      omega⟩
  rw [← Nat.card_fin (n := N + 1)]
  apply Nat.card_le_card_of_injective code
  intro e f same
  have eFixed := eqs e
  have fFixed := eqs f
  have eTotal := exponent_total e.val.val
  have fTotal := exponent_total f.val.val
  have same' : e.val.val.val 0 = f.val.val.val 0 := congrArg Fin.val same
  apply Subtype.ext
  apply Subtype.ext
  apply exponent_ext <;> omega

/-- Put a second copy of the selected exponents into their partners' places,
with a separate place for any fixed exponent. -/
private theorem two_mul_card_selected_le {α : Type*} [Finite α] (good : α → Prop)
    (f : α → α) (hf : Function.Injective f)
    (separates : ∀ a, good a → good (f a) → f a = a) :
    2 * Nat.card {a // good a} ≤ Nat.card α + Nat.card {a // f a = a} := by
  classical
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite {a : α // good a}
  let _ := Fintype.ofFinite {a : α // f a = a}
  let place : {a // good a} ⊕ {a // good a} → α ⊕ {a // f a = a}
    | .inl a => .inl a.val
    | .inr a => if h : f a.val = a.val then .inr ⟨a.val, h⟩ else .inl (f a.val)
  have injective : Function.Injective place := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
    · by_cases hb : f b.val = b.val
      · simp [place, hb] at h
      · have h' : a.val = f b.val := by simpa [place, hb] using h
        exact (hb (separates b.val b.property (h' ▸ a.property))).elim
    · by_cases ha : f a.val = a.val
      · simp [place, ha] at h
      · have h' : f a.val = b.val := by simpa [place, ha] using h
        exact (ha (separates a.val a.property (h'.symm ▸ b.property))).elim
    · by_cases ha : f a.val = a.val <;> by_cases hb : f b.val = b.val
      · exact congrArg Sum.inr (Subtype.ext (by simpa [place, ha, hb] using h))
      · simp [place, ha, hb] at h
      · simp [place, ha, hb] at h
      · exact congrArg Sum.inr (Subtype.ext (hf (by simpa [place, ha, hb] using h)))
  simpa only [Nat.card_sum, two_mul] using Nat.card_le_card_of_injective place injective

private theorem four_mul_card_representative_le (N : ℕ) :
    4 * Nat.card (Representative N) ≤ (2 * N + 3).choose 3 + 3 * (N + 1) := by
  have signCount := (two_mul_card_selected_le (@signAdmissible N) flipParity
    flipParity_involutive.injective flipParity_fixed_of_signAdmissible).trans
    (Nat.add_le_add_left (card_fixed_flipParity N) _)
  rw [card_exponent] at signCount
  have rowCount := (two_mul_card_selected_le (fun e : SignExponent N => rowOrdered e.val)
    swapSignRows swapSignRows_injective (fun e h hs =>
      Subtype.ext (swapRows_fixed_of_rowOrdered e.val h hs))).trans
    (Nat.add_le_add_left (card_fixed_swapSignRows N) _)
  change 2 * Nat.card (SignExponent N) ≤ (2 * N + 3).choose 3 + (N + 1) at signCount
  change 2 * Nat.card (Representative N) ≤ Nat.card (SignExponent N) + (N + 1) at rowCount
  omega

variable {K : Type*} [CommRing K]

private noncomputable def swapSubstitution (ζ : K) :=
  matrixEntrySubstitution !![0, ζ; ζ, 0]

private noncomputable def signSubstitution (ζ : K) :=
  matrixEntrySubstitution !![ζ, 0; 0, -ζ]

/-- Polynomials fixed by the substitutions from both Pauli generators. -/
noncomputable def pauliInvariantAlgebra (ζ : K) : Subalgebra K (MvPolynomial (Fin 4) K) :=
  (matrixEntrySubstitution !![0, ζ; ζ, 0]).equalizer (AlgHom.id K _) ⊓
    (matrixEntrySubstitution !![ζ, 0; 0, -ζ]).equalizer (AlgHom.id K _)

@[simp] theorem mem_pauliInvariantAlgebra (ζ : K) (p : MvPolynomial (Fin 4) K) :
    p ∈ pauliInvariantAlgebra ζ ↔
      matrixEntrySubstitution !![0, ζ; ζ, 0] p = p ∧
      matrixEntrySubstitution !![ζ, 0; 0, -ζ] p = p :=
  Iff.rfl

/-- The degree-`2*N` component of the Pauli invariant algebra. -/
noncomputable def pauliInvariantSubmodule (ζ : K) (N : ℕ) :
    Submodule K (MvPolynomial (Fin 4) K) :=
  homogeneousSubmodule (Fin 4) K (2 * N) ⊓ (pauliInvariantAlgebra ζ).toSubmodule

@[simp] theorem mem_pauliInvariantSubmodule (ζ : K) (N : ℕ) (p : MvPolynomial (Fin 4) K) :
    p ∈ pauliInvariantSubmodule ζ N ↔ p.IsHomogeneous (2 * N) ∧
      matrixEntrySubstitution !![0, ζ; ζ, 0] p = p ∧
      matrixEntrySubstitution !![ζ, 0; 0, -ζ] p = p :=
  Iff.rfl

private theorem swapSubstitution_X (ζ : K) (i : Fin 4) :
    swapSubstitution ζ (X i) = C ζ * X (![2, 3, 0, 1] i) := by
  rw [swapSubstitution, matrixEntrySubstitution_X]
  fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three]

private theorem signSubstitution_X (ζ : K) (i : Fin 4) :
    signSubstitution ζ (X i) = C (![ζ, ζ, -ζ, -ζ] i) * X i := by
  rw [signSubstitution, matrixEntrySubstitution_X]
  fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three]

private theorem monomial_eq_four (d : Fin 4 →₀ ℕ) (c : K) :
    monomial d c = C c * (X 0 ^ d 0 * X 1 ^ d 1 * X 2 ^ d 2 * X 3 ^ d 3) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four]

private theorem substitution_C
    (f : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 4) K) (c : K) :
    f (C c) = C c := by
  simpa only [algebraMap_eq] using f.commutes c

private theorem swapSubstitution_monomial (ζ : K) {N : ℕ} (e : Exponent N) (c : K) :
    swapSubstitution ζ (monomial e.val c) =
      monomial (swapRows e).val (c * ζ ^ (2 * N)) := by
  have powTotal := congrArg (ζ ^ ·) (exponent_total e).symm
  rw [monomial_eq_four e.val c, monomial_eq_four (swapRows e).val (c * ζ ^ (2 * N)),
    powTotal]
  simp only [map_mul, map_pow, substitution_C, swapSubstitution_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, swapRows, exponentOf_apply,
    mul_pow, pow_add]
  ac_rfl

private theorem signSubstitution_monomial (ζ : K) {N : ℕ} (e : Exponent N) (c : K) :
    signSubstitution ζ (monomial e.val c) =
      monomial e.val (c * (ζ ^ (2 * N) * (-1) ^ (e.val 2 + e.val 3))) := by
  have negPow (n : ℕ) : (C (-ζ) : MvPolynomial (Fin 4) K) ^ n = C (-1) ^ n * C ζ ^ n := by
    rw [show -ζ = -1 * ζ by simp, map_mul, mul_pow]
  have powTotal := congrArg (ζ ^ ·) (exponent_total e).symm
  rw [monomial_eq_four e.val c, monomial_eq_four e.val (c * (ζ ^ (2 * N) *
    (-1) ^ (e.val 2 + e.val 3))), powTotal]
  simp only [map_mul, map_pow, substitution_C, signSubstitution_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, mul_pow, pow_add, negPow]
  ac_rfl

private theorem exponent_mem_iff {N : ℕ} (d : Fin 4 →₀ ℕ) :
    d ∈ (Finset.univ : Finset (Fin 4)).finsuppAntidiag (2 * N) ↔ d.degree = 2 * N := by
  simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]

private theorem eq_sum_exponents {N : ℕ} {p : MvPolynomial (Fin 4) K}
    (hp : p.IsHomogeneous (2 * N)) :
    p = ∑ e : Exponent N, monomial e.val (p.coeff e.val) := by
  classical
  ext d
  rw [coeff_sum]
  by_cases degree : d.degree = 2 * N
  · let e : Exponent N := ⟨d, (exponent_mem_iff d).2 degree⟩
    have ne (f : Exponent N) (hf : f ≠ e) : f.val ≠ d := fun h => hf (Subtype.ext h)
    rw [Finset.sum_eq_single e]
    · simp [e, coeff_monomial]
    · intro f _ hf
      simp [coeff_monomial, ne f hf]
    · simp
  · rw [hp.coeff_eq_zero degree]
    symm
    apply Finset.sum_eq_zero
    intro e _
    have ne : e.val ≠ d := by
      intro eq
      exact degree (eq ▸ (exponent_mem_iff e.val).1 e.property)
    simp [coeff_monomial, ne]

/-- Compute a coefficient after a substitution that permutes and rescales
the monomials of the given degree. -/
private theorem coeff_substitution {N : ℕ}
    (f : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 4) K)
    (permute : Exponent N → Exponent N) (injective : Function.Injective permute)
    (scale : Exponent N → K)
    (monomial_image : ∀ e c, f (monomial e.val c) =
      monomial (permute e).val (c * scale e))
    {p : MvPolynomial (Fin 4) K} (degree : p.IsHomogeneous (2 * N)) (e : Exponent N) :
    (f p).coeff (permute e).val = p.coeff e.val * scale e := by
  classical
  conv_lhs => rw [eq_sum_exponents degree, map_sum]
  simp_rw [coeff_sum, monomial_image, coeff_monomial]
  rw [Finset.sum_eq_single e]
  · simp
  · intro k _ hk
    have ne : (permute k).val ≠ (permute e).val := fun h => hk (injective (Subtype.ext h))
    simp [ne]
  · simp

private theorem coeff_swap_fixed (ζ : K) {N : ℕ}
    {p : MvPolynomial (Fin 4) K} (degree : p.IsHomogeneous (2 * N))
    (fixed : swapSubstitution ζ p = p) (e : Exponent N) :
    p.coeff (swapRows e).val = p.coeff e.val * ζ ^ (2 * N) := by
  simpa only [fixed] using coeff_substitution (swapSubstitution ζ) swapRows
    swapRows_involutive.injective (fun _ => ζ ^ (2 * N)) (swapSubstitution_monomial ζ) degree e

private theorem coeff_zero_of_not_signAdmissible [IsDomain K] [CharZero K] {ζ : K}
    (hζ : ζ ^ 2 = -1) {N : ℕ}
    {p : MvPolynomial (Fin 4) K} (degree : p.IsHomogeneous (2 * N))
    (fixed : signSubstitution ζ p = p) (e : Exponent N) (h : ¬ signAdmissible e) :
    p.coeff e.val = 0 := by
  have flip : ζ ^ (2 * N) * (-1) ^ (e.val 2 + e.val 3) = -1 := by
    have odd : (N + (e.val 2 + e.val 3)) % 2 = 1 := by
      unfold signAdmissible at h
      omega
    rw [pow_mul, hζ, ← pow_add, show N + (e.val 2 + e.val 3) =
      2 * ((N + (e.val 2 + e.val 3)) / 2) + 1 by omega, pow_succ, pow_mul]
    simp
  have eq : p.coeff e.val = p.coeff e.val * (-1) := by
    simpa only [id_eq, fixed, flip] using coeff_substitution (signSubstitution ζ) id
      Function.injective_id (fun i => ζ ^ (2 * N) * (-1) ^ (i.val 2 + i.val 3))
      (signSubstitution_monomial ζ) degree e
  rw [mul_neg_one] at eq
  have double : (2 : K) * p.coeff e.val = 0 := by
    rw [two_mul]
    exact (congrArg (p.coeff e.val + ·) eq).trans (add_neg_cancel _)
  exact (mul_eq_zero.mp double).resolve_left two_ne_zero

private noncomputable def representativeCoefficients (ζ : K) (N : ℕ) :
    pauliInvariantSubmodule ζ N →ₗ[K] (Representative N → K) where
  toFun p e := p.val.coeff e.val.val.val
  map_add' p q := by
    funext e
    exact (coeffAddMonoidHom e.val.val.val).map_add p.val q.val
  map_smul' r p := by ext e; exact coeff_smul _ _ _

private theorem representativeCoefficients_injective [IsDomain K] [CharZero K]
    {ζ : K} (hζ : ζ ^ 2 = -1) (N : ℕ) :
    Function.Injective (representativeCoefficients ζ N) := by
  intro p q same
  obtain ⟨pDegree, pSwap, pSign⟩ := (mem_pauliInvariantSubmodule ζ N p.val).1 p.property
  obtain ⟨qDegree, qSwap, qSign⟩ := (mem_pauliInvariantSubmodule ζ N q.val).1 q.property
  apply Subtype.ext
  ext d
  by_cases hd : d.degree = 2 * N
  · let e : Exponent N := ⟨d, (exponent_mem_iff d).2 hd⟩
    change p.val.coeff e.val = q.val.coeff e.val
    by_cases admissible : signAdmissible e
    · rcases rowOrdered_or_swapRows e with ordered | swapped
      · exact congrFun same ⟨⟨e, admissible⟩, ordered⟩
      · let r : Representative N := ⟨swapSignRows ⟨e, admissible⟩, swapped⟩
        have h := congrFun same r
        change p.val.coeff (swapRows e).val = q.val.coeff (swapRows e).val at h
        rw [coeff_swap_fixed ζ pDegree pSwap e, coeff_swap_fixed ζ qDegree qSwap e] at h
        have nonzero : ζ ≠ 0 := by rintro rfl; simp at hζ
        exact mul_right_cancel₀ (pow_ne_zero _ nonzero) h
    · rw [coeff_zero_of_not_signAdmissible hζ pDegree pSign e admissible,
        coeff_zero_of_not_signAdmissible hζ qDegree qSign e admissible]
  · rw [pDegree.coeff_eq_zero hd, qDegree.coeff_eq_zero hd]

/-- The two Pauli symmetries leave at most one quarter of the homogeneous
monomial count, with a linear correction from fixed monomials. -/
theorem four_mul_finrank_pauliInvariantSubmodule_le {k : Type*} [Field k] [CharZero k]
    {ζ : k} (hζ : ζ ^ 2 = -1) (N : ℕ) :
    4 * Module.finrank k (pauliInvariantSubmodule ζ N) ≤
      (2 * N + 3).choose 3 + 3 * (N + 1) := by
  classical
  let _ := Fintype.ofFinite (Representative N)
  have rankBound : Module.finrank k (pauliInvariantSubmodule ζ N) ≤
      Nat.card (Representative N) := by
    simpa only [Module.finrank_pi, Nat.card_eq_fintype_card] using
      LinearMap.finrank_le_finrank_of_injective (representativeCoefficients_injective hζ N)
  exact (Nat.mul_le_mul_left 4 rankBound).trans (four_mul_card_representative_le N)

end Undec.SingleConstraint
