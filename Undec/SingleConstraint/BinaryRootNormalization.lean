module

public import Undec.SingleConstraint.BinaryForms

/-! Normalizing three distinct roots by special-linear substitution. -/

@[expose] public section

namespace Undec.SingleConstraint

open MvPolynomial
open scoped Matrix

variable {K : Type} [Field K]

/-- A determinant-one change of variables sends any three distinguished
roots to the roots of X, Y, and X + Y. -/
theorem exists_normalized_binaryRoots [IsAlgClosed K] {n : ℕ} (p : BinaryForm K n)
    (roots : HasThreeDistinctLinearFactors p.val) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) K,
      X 0 * X 1 * (X 0 + X 1) ∣ (binaryRepresentation n g p).val := by
  obtain ⟨u, v, w, huv, hwv, huw, factors⟩ := roots
  let uv := u 0 * v 1 - u 1 * v 0
  let wv := w 0 * v 1 - w 1 * v 0
  let uw := u 0 * w 1 - u 1 * w 0
  let h : Matrix (Fin 2) (Fin 2) K :=
    !![v 1 * wv⁻¹, -u 1 * uw⁻¹; -v 0 * wv⁻¹, u 0 * uw⁻¹]
  have determinant : h.det = uv * wv⁻¹ * uw⁻¹ := by
    unfold h
    rw [Matrix.det_fin_two_of]
    unfold uv
    ring
  have hNe : h.det ≠ 0 := by
    rw [determinant]
    exact mul_ne_zero (mul_ne_zero huv (inv_ne_zero hwv)) (inv_ne_zero huw)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq h.det⁻¹ (by decide : 0 < 2)
  have d : (r • h).det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin, hr, inv_mul_cancel₀ hNe]
  let g : Matrix.SpecialLinearGroup (Fin 2) K := ⟨r • h, d⟩
  refine ⟨g⁻¹, ?_⟩
  change _ ∣ binarySubstitution K (g⁻¹)⁻¹.val p.val
  rw [inv_inv]
  have ru₀ : (u ᵥ* g.val) 0 = r * uv * wv⁻¹ := by
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    change u 0 * (r * (v 1 * wv⁻¹)) + u 1 * (r * (-v 0 * wv⁻¹)) = _
    unfold uv
    ring
  have ru₁ : (u ᵥ* g.val) 1 = 0 := by
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    change u 0 * (r * (-u 1 * uw⁻¹)) + u 1 * (r * (u 0 * uw⁻¹)) = 0
    ring
  have rv₀ : (v ᵥ* g.val) 0 = 0 := by
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    change v 0 * (r * (v 1 * wv⁻¹)) + v 1 * (r * (-v 0 * wv⁻¹)) = 0
    ring
  have rv₁ : (v ᵥ* g.val) 1 = r * uv * uw⁻¹ := by
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    change v 0 * (r * (-u 1 * uw⁻¹)) + v 1 * (r * (u 0 * uw⁻¹)) = _
    unfold uv
    ring
  have rw₀ : (w ᵥ* g.val) 0 = r := by
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    change w 0 * (r * (v 1 * wv⁻¹)) + w 1 * (r * (-v 0 * wv⁻¹)) = _
    calc
      _ = r * (wv * wv⁻¹) := by unfold wv; ring
      _ = r := by rw [mul_inv_cancel₀ (show wv ≠ 0 from hwv), mul_one]
  have rw₁ : (w ᵥ* g.val) 1 = r := by
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    change w 0 * (r * (-u 1 * uw⁻¹)) + w 1 * (r * (u 0 * uw⁻¹)) = _
    calc
      _ = r * (uw * uw⁻¹) := by unfold uw; ring
      _ = r := by rw [mul_inv_cancel₀ (show uw ≠ 0 from huw), mul_one]
  obtain ⟨t, identity⟩ := factors
  rw [identity, map_mul, map_mul, map_mul,
    binarySubstitution_binaryLinearForm, binarySubstitution_binaryLinearForm, binarySubstitution_binaryLinearForm]
  simp only [binaryLinearForm, ru₀, ru₁, rv₀, rv₁, rw₀, rw₁, map_zero, zero_mul, add_zero, zero_add]
  refine ⟨C (r * uv * wv⁻¹) * C (r * uv * uw⁻¹) * C r *
    binarySubstitution K g.val t, ?_⟩
  ring

/-- Special-linear substitution is injective on binary forms. -/
theorem binaryRepresentation_injective {n : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    Function.Injective (binaryRepresentation n g) := by
  intro p q equal
  have h := congrArg (binaryRepresentation n g⁻¹) equal
  change (binaryRepresentation n g⁻¹ * binaryRepresentation n g) p =
    (binaryRepresentation n g⁻¹ * binaryRepresentation n g) q at h
  simpa only [← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] using h

end Undec.SingleConstraint
