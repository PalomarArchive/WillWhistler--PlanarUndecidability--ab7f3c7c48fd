module

public import Undec.SingleConstraint.TraceInvariants
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Simultaneous conjugation by `GL₂` and by `SL₂` has the same invariants. -/

@[expose] public section

open scoped Matrix TensorProduct

namespace Undec.TraceInvariants

variable {K : Type*} [Field K]

private theorem stdRep_scalar (n : ℕ) (u : Kˣ) :
    TauCeti.stdRep K n (Matrix.GeneralLinearGroup.scalar (Fin n) u) =
      (u : K) • (1 : Module.End K (Fin n → K)) := by
  apply LinearMap.ext
  intro v
  simp only [TauCeti.stdRep_apply_apply, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    ← Matrix.smul_one_eq_diagonal, Matrix.smul_mulVec, Matrix.one_mulVec, LinearMap.smul_apply,
    Module.End.one_apply]

/-- A scalar matrix factor has no effect on conjugation. -/
theorem conjugate_mul_scalar {n : ℕ} (g : GL (Fin n) K) (u : Kˣ) :
    conjugate K (g * Matrix.GeneralLinearGroup.scalar (Fin n) u) = conjugate K g := by
  apply LinearMap.ext
  intro X
  simp only [conjugate, sandwich_apply, map_mul, mul_inv_rev, ← map_inv (Matrix.GeneralLinearGroup.scalar (Fin n)),
    stdRep_scalar, smul_mul_assoc, one_mul, mul_one, mul_smul_comm, smul_smul, Units.inv_mul, one_smul]

/-- Scaling an invertible two-by-two matrix to determinant one preserves conjugation. -/
theorem exists_sl_conjugation_smul [IsAlgClosed K] (g : GL (Fin 2) K) :
    ∃ (u : Kˣ) (s : Matrix.SpecialLinearGroup (Fin 2) K), s.val = (u : K) • g.val ∧
      conjugate K (Matrix.SpecialLinearGroup.toGL s) = conjugate K g := by
  let d := Matrix.GeneralLinearGroup.det g
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (d : K) (by decide : 0 < 2)
  have hx0 : x ≠ 0 := by
    intro h
    exact d.ne_zero (hx.symm.trans (by rw [h]; norm_num))
  let u := Units.mk0 x hx0
  have hpow : u ^ 2 = d := Units.ext hx
  let h := g * Matrix.GeneralLinearGroup.scalar (Fin 2) u⁻¹
  have hd : Matrix.GeneralLinearGroup.det h = 1 := by
    change Matrix.GeneralLinearGroup.det (g * Matrix.GeneralLinearGroup.scalar (Fin 2) u⁻¹) = 1
    rw [map_mul, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, inv_pow, hpow]
    exact mul_inv_cancel d
  let s := (Matrix.SpecialLinearGroup.toGLKerEquiv (n := Fin 2) (R := K)).symm ⟨h, hd⟩
  have hs : Matrix.SpecialLinearGroup.toGL s = h :=
    congrArg Subtype.val ((Matrix.SpecialLinearGroup.toGLKerEquiv (n := Fin 2) (R := K)).apply_symm_apply ⟨h, hd⟩)
  refine ⟨u⁻¹, s, ?_, (congrArg (conjugate K) hs).trans (conjugate_mul_scalar g u⁻¹)⟩
  have hsval := congrArg (fun x : GL (Fin 2) K => x.val) hs
  simpa only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, h, Matrix.GeneralLinearGroup.coe_mul,
    Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
    Matrix.mul_smul, mul_one] using hsval

/-- Over an algebraically closed field every `GL₂` conjugation is an `SL₂` conjugation. -/
theorem exists_sl_conjugation [IsAlgClosed K] (g : GL (Fin 2) K) :
    ∃ s : Matrix.SpecialLinearGroup (Fin 2) K, conjugate K (Matrix.SpecialLinearGroup.toGL s) = conjugate K g := by
  obtain ⟨_, s, _, hs⟩ := exists_sl_conjugation_smul g
  exact ⟨s, hs⟩

/-- The replacement of an invertible matrix by determinant-one conjugation works in every tensor degree. -/
theorem exists_sl_conjugateTensor [IsAlgClosed K] (n : ℕ) (g : GL (Fin 2) K) :
    ∃ s : Matrix.SpecialLinearGroup (Fin 2) K,
      conjugateTensor K n (Matrix.SpecialLinearGroup.toGL s) = conjugateTensor K n g := by
  obtain ⟨s, hs⟩ := exists_sl_conjugation g
  exact ⟨s, congrArg (fun f => PiTensorProduct.map (fun _ : Fin n => f)) hs⟩

end Undec.TraceInvariants
