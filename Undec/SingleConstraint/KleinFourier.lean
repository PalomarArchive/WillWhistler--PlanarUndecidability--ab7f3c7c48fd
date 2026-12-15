module

public import Undec.SingleConstraint.PauliWords
public import Undec.Network.Expansion

/-! The four Klein characters and total-degree projection. -/

@[expose] public section

namespace Undec.SingleConstraint

open scoped BigOperators

noncomputable def character (g : Klein) (x : Fin 4) : Qbar := (kleinCharacter g (kleinNumber x) : ℤ)

@[simp] theorem character_zero (x : Fin 4) : character 0 x = 1 := by
  simp [character, kleinCharacter, binarySign]

theorem character_add (g h : Klein) (x : Fin 4) : character (g + h) x = character g x * character h x := by
  unfold character kleinCharacter
  simp only [Prod.fst_add, Prod.snd_add, add_mul]
  rw [show g.1 * (kleinNumber x).1 + h.1 * (kleinNumber x).1 +
      (g.2 * (kleinNumber x).2 + h.2 * (kleinNumber x).2) =
      (g.1 * (kleinNumber x).1 + g.2 * (kleinNumber x).2) +
      (h.1 * (kleinNumber x).1 + h.2 * (kleinNumber x).2) by ac_rfl,
    binarySign_add, Int.cast_mul]

private theorem character_sum_integer : ∀ g : Klein,
    (∑ x : Fin 4, kleinCharacter g (kleinNumber x)) = if g = 0 then 4 else 0 := by decide

theorem character_sum (g : Klein) : (∑ x : Fin 4, character g x) = if g = 0 then 4 else 0 := by
  have eq := congrArg (Int.castRingHom Qbar) (character_sum_integer g)
  simp only [map_sum, apply_ite (Int.castRingHom Qbar), map_ofNat, map_zero] at eq
  exact eq

theorem character_pairing (g h : Klein) :
    (∑ x, character g x * character h x) = if g = h then 4 else 0 := by
  simp_rw [← character_add, character_sum]
  have eq : g + h = 0 ↔ g = h := by
    constructor
    · intro zero
      exact (add_left_cancel (zero.trans (klein_add_self g).symm)).symm
    · rintro rfl
      exact klein_add_self _
  simp only [eq]

/-- The four Klein characters are linearly independent by orthogonality. -/
theorem kleinCharacters_linearIndependent :
    LinearIndependent Qbar (fun i : Fin 4 => character (kleinNumber i)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro coeff zero i
  have zeroAt (x : Fin 4) : (∑ j, coeff j * character (kleinNumber j) x) = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun zero x
  have equation : coeff i * 4 = 0 := by
    calc
      _ = ∑ j, coeff j * ∑ x, character (kleinNumber j) x * character (kleinNumber i) x := by
        simp_rw [character_pairing, kleinNumber.injective.eq_iff, mul_ite, mul_zero]
        simp
      _ = ∑ x, (∑ j, coeff j * character (kleinNumber j) x) * character (kleinNumber i) x := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      _ = 0 := by simp [zeroAt]
  exact (mul_eq_zero.mp equation).resolve_right (by norm_num)

/-- The four point characters as a lettering by their Klein degrees. -/
noncomputable def kleinLettering : Lettering 4 (Multiplicative Klein) where
  letter i := character (kleinNumber i)
  independent := kleinCharacters_linearIndependent
  deg i := Multiplicative.ofAdd (kleinNumber i)

theorem kleinLettering_dual (i x : Fin 4) :
    kleinLettering.dualLetter i x = character (kleinNumber i) x / 4 := by
  suffices kleinLettering.dualLetter i = fun x => character (kleinNumber i) x / 4 from congrFun this x
  apply kleinLettering.dualLetter_eq
  intro j
  change (∑ x, character (kleinNumber i) x / 4 * character (kleinNumber j) x) = _
  calc
    _ = (∑ x, character (kleinNumber i) x * character (kleinNumber j) x) / 4 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [character_pairing]
      by_cases eq : j = i
      · subst j
        norm_num
      · simp [eq, Ne.symm eq]

def totalKleinDegree {n : ℕ} (a : Fin n → Fin 4) : Klein := (List.ofFn (kleinNumber ∘ a)).sum

theorem product_characters (g : List Klein) (x : Fin 4) :
    (g.map fun h => character h x).prod = character g.sum x := by
  induction g with
  | nil => simp
  | cons g rest ih => simp [ih, character_add]

theorem equality_kleinFactor {n : ℕ} (positive : 0 < n) (a : Fin n → Fin 4) :
    (equality Qbar 4 n).onLetters (fun i => kleinLettering.letter (a i)) =
      if totalKleinDegree a = 0 then 4 else 0 := by
  refine (Lettering.equality_onLetters positive (fun i => kleinLettering.letter (a i))).trans ?_
  have product (x : Fin 4) : (∏ i : Fin n, kleinLettering.letter (a i) x) = character (totalKleinDegree a) x := by
    rw [totalKleinDegree, ← product_characters, List.map_ofFn, Fin.prod_ofFn]
    rfl
  simp only [product, character_sum]

/-- Reconstruction from a specified list of Fourier coefficients. -/
noncomputable def kleinTensor {n : ℕ} (coeff : (Fin n → Fin 4) → Qbar) : Signature Qbar 4 :=
  ⟨n, fun x => ∑ a, coeff a * (kleinLettering.tile a).table x⟩

theorem coefficient_kleinTensor {n : ℕ} (coeff : (Fin n → Fin 4) → Qbar) (a : Fin n → Fin 4) :
    kleinLettering.coefficient (kleinTensor coeff) a = coeff a := by
  classical
  let S := kleinTensor coeff
  change (∑ x : Fin n → Fin 4, (∑ t : Fin n → Fin 4, coeff t * (kleinLettering.tile t).table x) *
    ∏ i, kleinLettering.dualLetter (a i) (x i)) = _
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  change (∑ t : Fin n → Fin 4, coeff t * kleinLettering.coefficient (kleinLettering.tile t) a) = _
  simp_rw [Lettering.coefficient_tile, mul_ite, mul_one, mul_zero]
  simp

/-- A ring around two copies projects their tensor product to total degree zero. -/
noncomputable def encircled (F : Signature Qbar 4) : Signature Qbar 4 :=
  kleinTensor fun a : Fin (F.arity + F.arity) → Fin 4 =>
    let left := a ∘ Fin.castAdd F.arity
    let right := a ∘ Fin.natAdd F.arity
    if totalKleinDegree left = totalKleinDegree right then
      kleinLettering.coefficient F left * kleinLettering.coefficient F right else 0

theorem encircled_nonzero (F : Signature Qbar 4) (nonzero : F.table ≠ 0) : (encircled F).table ≠ 0 := by
  classical
  have existsA : ∃ a, kleinLettering.coefficient F a ≠ 0 := by
    by_contra none
    apply nonzero
    funext x
    rw [kleinLettering.tensor_expansion F x]
    apply Finset.sum_eq_zero
    intro a _
    simp [not_ne_iff.mp (fun ha => none ⟨a, ha⟩)]
  obtain ⟨a, ha⟩ := existsA
  intro zero
  have hz := coefficient_kleinTensor (fun b : Fin (F.arity + F.arity) → Fin 4 =>
    let left := b ∘ Fin.castAdd F.arity
    let right := b ∘ Fin.natAdd F.arity
    if totalKleinDegree left = totalKleinDegree right then
      kleinLettering.coefficient F left * kleinLettering.coefficient F right else 0) (Fin.append a a)
  change kleinLettering.coefficient (encircled F) (Fin.append a a) = _ at hz
  have coefficientZero : kleinLettering.coefficient (encircled F) (Fin.append a a) = 0 := by
    simp [Lettering.coefficient, Signature.onLetters, zero]
  rw [coefficientZero] at hz
  have eqLeft : Fin.append a a ∘ Fin.castAdd F.arity = a := funext (Fin.append_left a a)
  have eqRight : Fin.append a a ∘ Fin.natAdd F.arity = a := funext (Fin.append_right a a)
  simp only [eqLeft, eqRight, ite_true, eq_self] at hz
  exact (mul_ne_zero ha ha) hz.symm

theorem totalKleinDegree_split {m n : ℕ} (a : Fin (m + n) → Fin 4) :
    totalKleinDegree a =
      totalKleinDegree (a ∘ Fin.castAdd n) + totalKleinDegree (a ∘ Fin.natAdd m) := by
  unfold totalKleinDegree
  rw [List.ofFn_add, List.sum_append]
  rfl

theorem encircled_balanced (F : Signature Qbar 4) (a : Fin (F.arity + F.arity) → Fin 4)
    (nonzero : kleinLettering.coefficient (encircled F) a ≠ 0) : totalKleinDegree a = 0 := by
  have eq : totalKleinDegree (a ∘ Fin.castAdd F.arity) = totalKleinDegree (a ∘ Fin.natAdd F.arity) := by
    by_contra different
    apply nonzero
    exact (coefficient_kleinTensor _ a).trans (ite_eq_right different)
  rw [totalKleinDegree_split, eq, klein_add_self]

end Undec.SingleConstraint
