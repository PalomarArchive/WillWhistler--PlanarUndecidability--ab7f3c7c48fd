module

public import Undec.Network.Lettering
public import Mathlib.NumberTheory.MulChar.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! Orthogonality and normalization of algebraic characters of finite abelian groups. -/

@[expose] public section

namespace Undec.Fourier.ManyBlocks

open scoped BigOperators

abbrev Character (G : Type) [CommGroup G] := MulChar G Qbar

/-- A finite abelian group has finitely many algebraic characters. -/
noncomputable scoped instance characterFintype (G : Type) [CommGroup G] [Finite G] :
    Fintype (Character G) :=
  Fintype.ofFinite _

private theorem enoughRoots (G : Type) [CommGroup G] [Finite G] :
    HasEnoughRootsOfUnity Qbar (Monoid.exponent Gˣ) := by
  let : NeZero (Monoid.exponent Gˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  infer_instance

/-- Each block has as many characters as elements. -/
theorem card_characters (G : Type) [CommGroup G] [Fintype G] :
    Fintype.card (Character G) = Fintype.card G := by
  let := enoughRoots G
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity]
  exact Nat.card_congr (toUnits : G ≃* Gˣ).symm.toEquiv

theorem character_sum {G : Type} [CommGroup G] [Fintype G] (χ : Character G) [Decidable (χ = 1)] :
    (∑ x, χ x) = if χ = 1 then (Fintype.card G : Qbar) else 0 := by
  by_cases h : χ = 1
  · subst χ
    have unit (x : G) : (1 : Character G) x = 1 := MulChar.one_apply (Group.isUnit x)
    simp [unit]
  · rw [ite_eq_right h, MulChar.sum_eq_zero_of_ne_one h]

theorem character_nonzero {G : Type} [CommGroup G] (χ : Character G) (x : G) : χ x ≠ 0 := by
  intro zero
  have h := map_mul χ x x⁻¹
  rw [mul_inv_cancel, map_one, zero, zero_mul] at h
  exact one_ne_zero h

/-- Orthogonality of the dual group, viewed as character values at a fixed point. -/
theorem sum_characters {G : Type} [CommGroup G] [Fintype G] (x : G) [Decidable (x = 1)] :
    (∑ χ : Character G, χ x) = if x = 1 then (Fintype.card G : Qbar) else 0 := by
  by_cases hx : x = 1
  · subst x
    simp [card_characters]
  · let := enoughRoots G
    obtain ⟨χ₀, hχ₀⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity G Qbar hx
    have translate : (∑ χ : Character G, (χ * χ₀) x) = ∑ χ : Character G, χ x :=
      Equiv.sum_comp (Equiv.mulRight χ₀) (fun χ => χ x)
    simp only [MulChar.mul_apply, ← Finset.sum_mul] at translate
    have cancel : (∑ χ : Character G, χ x) * (χ₀ x - 1) = 0 := by
      rw [mul_sub, mul_one, translate, sub_self]
    rw [ite_eq_right hx]
    exact (mul_eq_zero.mp cancel).resolve_right (sub_ne_zero.mpr hχ₀)

/-- The complex embedding used to specify the positive normalization of all blocks. -/
noncomputable def complexEmbedding : Qbar →ₐ[ℚ] ℂ := IsAlgClosed.lift

private theorem exists_normalizer_complex (G : Type) [Fintype G] :
    ∃ r : Qbar, complexEmbedding r = (Real.sqrt ((Fintype.card G : ℝ)⁻¹) : ℂ) := by
  obtain ⟨r, square⟩ := IsAlgClosed.exists_pow_nat_eq ((Fintype.card G : Qbar)⁻¹) (n := 2) (by decide)
  have nonneg : 0 ≤ (Fintype.card G : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have matching : (complexEmbedding r) ^ 2 = (Real.sqrt ((Fintype.card G : ℝ)⁻¹) : ℂ) ^ 2 := by
    rw [← map_pow, square, map_inv₀, map_natCast, ← Complex.ofReal_pow,
      Real.sq_sqrt nonneg, Complex.ofReal_inv, Complex.ofReal_natCast]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ matching with h | h
  · exact ⟨r, h⟩
  · exact ⟨-r, by rw [map_neg, h, neg_neg]⟩

/-- The normalization scalar is the positive square root of the reciprocal block size. -/
@[no_expose] noncomputable def normalizer (G : Type) [Fintype G] : Qbar :=
  (exists_normalizer_complex G).choose

theorem normalizer_complex (G : Type) [Fintype G] :
    complexEmbedding (normalizer G) = (Real.sqrt ((Fintype.card G : ℝ)⁻¹) : ℂ) :=
  (exists_normalizer_complex G).choose_spec

theorem normalizer_sq (G : Type) [Fintype G] :
    (normalizer G) ^ 2 = (Fintype.card G : Qbar)⁻¹ := by
  apply complexEmbedding.injective
  change complexEmbedding (normalizer G ^ 2) = complexEmbedding ((Fintype.card G : Qbar)⁻¹)
  have nonneg : 0 ≤ (Fintype.card G : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  rw [map_pow, normalizer_complex, ← Complex.ofReal_pow, Real.sq_sqrt nonneg,
    Complex.ofReal_inv, Complex.ofReal_natCast, map_inv₀, map_natCast]

theorem normalizer_sq_mul_card (G : Type) [Fintype G] [Nonempty G] :
    normalizer G ^ 2 * (Fintype.card G : Qbar) = 1 := by
  rw [normalizer_sq, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- In complex coordinates the equality scale is the block size to the power `1 - k/2`. -/
theorem normalizer_pow_mul_card_complex (G : Type) [Fintype G] [Nonempty G] (k : ℕ) :
    complexEmbedding (normalizer G ^ k * (Fintype.card G : Qbar)) =
      ((Fintype.card G : ℝ) ^ (1 - (k : ℝ) / 2) : ℝ) := by
  have positive : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [map_mul, map_pow, normalizer_complex, map_natCast, ← Complex.ofReal_pow,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_eq_inv_rpow,
    ← Real.rpow_natCast, ← Real.rpow_mul positive.le,
    ← Real.rpow_add_one (ne_of_gt positive)]
  congr 1
  ring

/-- At a point of a block the inverse character is the inverse of its value. -/
theorem character_inv_value {G : Type} [CommGroup G] (χ : Character G) (x : G) :
    χ⁻¹ x = (χ x)⁻¹ := MulChar.inv_apply_eq_inv' χ x

/-- Inverse characters are complex conjugates under any complex embedding. -/
theorem character_inv_conj {G : Type} [CommGroup G] [Fintype G]
    (emb : Qbar →ₐ[ℚ] ℂ) (χ : Character G) (x : G) :
    emb (χ⁻¹ x) = star (emb (χ x)) := by
  have pow : (emb (χ x)) ^ Fintype.card G = 1 := by
    rw [← map_pow, ← map_pow, pow_card_eq_one, map_one, map_one]
  rw [character_inv_value, map_inv₀]
  exact Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one pow Fintype.card_ne_zero)

/-- In one block, normalized characters pair with their inverse characters. -/
theorem normalized_pairing {G : Type} [CommGroup G] [Fintype G] (χ ψ : Character G)
    [Decidable (ψ = χ⁻¹)] :
    (∑ x, (normalizer G * χ x) * (normalizer G * ψ x)) = if ψ = χ⁻¹ then 1 else 0 := by
  classical
  calc
    _ = normalizer G ^ 2 * (∑ x, (χ * ψ) x) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [MulChar.mul_apply]; ring
    _ = _ := by
      have same : (χ * ψ = 1) ↔ ψ = χ⁻¹ := by rw [mul_comm, mul_eq_one_iff_eq_inv]
      rw [character_sum, ite_congr (propext same) (fun _ => rfl) (fun _ => rfl)]
      by_cases h : ψ = χ⁻¹
      · simp only [h, ite_true, normalizer_sq_mul_card]
      · simp only [h, ite_false, mul_zero]

/-- Completeness of the normalized characters on one block, in point coordinates. -/
theorem normalized_copairing {G : Type} [CommGroup G] [Fintype G] (x y : G)
    [Decidable (x = y)] :
    (∑ χ : Character G, (normalizer G * χ x) * (normalizer G * χ⁻¹ y)) =
      if x = y then 1 else 0 := by
  classical
  calc
    _ = normalizer G ^ 2 * (∑ χ : Character G, χ (x * y⁻¹)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [character_inv_value, map_mul, map_inv]
      ring
    _ = _ := by
      rw [sum_characters]
      by_cases h : x = y
      · simp only [h, mul_inv_cancel, ite_true, normalizer_sq_mul_card]
      · have h' : x * y⁻¹ ≠ 1 := fun hh => h (mul_inv_eq_one.mp hh)
        simp only [h, h', ite_false, mul_zero]

end Undec.Fourier.ManyBlocks
