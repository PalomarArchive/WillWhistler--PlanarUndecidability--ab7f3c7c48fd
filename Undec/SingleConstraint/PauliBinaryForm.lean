module

public import Undec.SingleConstraint.BinaryTensorForms
public import Undec.SingleConstraint.BinaryRootMultiplicity
public import Undec.SingleConstraint.ConjugationNormalization
public import Undec.SingleConstraint.PauliTensor

/-! Even-degree binary forms extracted from tensors fixed by Pauli conjugation. -/

@[expose] public section

namespace Undec.SingleConstraint

open TraceInvariants
open scoped BigOperators Matrix TensorProduct

theorem pauli_swap_matrix : pauli ((1, 0) : Klein) = !![(0 : Qbar), 1; 1, 0] := by
  have h : pauliInteger ((1, 0) : Klein) = !![(0 : ℤ), 1; 1, 0] := by decide
  rw [pauli, h]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

theorem pauli_sign_matrix : pauli ((0, 1) : Klein) = !![(1 : Qbar), 0; 0, -1] := by
  have h : pauliInteger ((0, 1) : Klein) = !![(1 : ℤ), 0; 0, -1] := by decide
  rw [pauli, h]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

private theorem conjugate_pauli_of_smul (ζ : Qbar) (hζ : ζ ≠ 0) (s : Matrix.SpecialLinearGroup (Fin 2) Qbar)
    (p : Klein) (entries : s.val = ζ • pauli p) :
    conjugate Qbar (Matrix.SpecialLinearGroup.toGL s) = conjugate Qbar (pauliUnit p) := by
  let u := Units.mk0 ζ hζ
  have scaled : Matrix.SpecialLinearGroup.toGL s = pauliUnit p * Matrix.GeneralLinearGroup.scalar (Fin 2) u := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    rw [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.GeneralLinearGroup.coe_mul,
      Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
      Matrix.mul_smul, mul_one, entries]
    rfl
  rw [scaled, conjugate_mul_scalar]

/-- A Pauli-fixed nonzero tensor has a nonzero binary image fixed by the
determinant-one Pauli generators, with balanced projective root multiplicities. -/
theorem exists_balanced_binaryForm {n : ℕ} (Y : MatrixTensor Qbar 2 n) (hne : Y ≠ 0)
    (fixedSwap : conjugateTensor Qbar n (pauliUnit (1, 0)) Y = Y)
    (fixedSign : conjugateTensor Qbar n (pauliUnit (0, 1)) Y = Y) :
    ∃ ζ : Qbar, ζ ^ 2 = -1 ∧ ∃ j ≤ n,
      ∃ f : MatrixTensor Qbar 2 n →ₗ[Qbar] BinaryForm Qbar (2 * j), f Y ≠ 0 ∧
        (∀ (g : Matrix.SpecialLinearGroup (Fin 2) Qbar) X,
          f (conjugateTensor Qbar n (Matrix.SpecialLinearGroup.toGL g) X) =
            binaryRepresentation (2 * j) g (f X)) ∧
        binarySubstitute (2 * j) !![0, ζ; ζ, 0] (f Y) = f Y ∧
        binarySubstitute (2 * j) !![ζ, 0; 0, -ζ] (f Y) = f Y ∧
        (0 < j → ∃ factors : Fin (2 * j) → Fin 2 → Qbar,
          (∀ i, factors i ≠ 0) ∧
          (∏ i, binaryLinearForm (factors i)) = (f Y).val ∧
          ∀ i, Nat.card {l : Fin (2 * j) // binaryRootDet (factors i) (factors l) = 0} ≤ j) := by
  obtain ⟨j, hj, f, fnz, equiv⟩ := exists_binaryForm_of_nonzero Qbar n Y hne
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Qbar) (by decide : 0 < 2)
  have hζ0 : ζ ≠ 0 := by
    intro zero
    norm_num [zero] at hζ
  let g₁ : Matrix.SpecialLinearGroup (Fin 2) Qbar :=
    ⟨!![0, ζ; ζ, 0], by simp [Matrix.det_fin_two_of, ← pow_two, hζ]⟩
  let g₂ : Matrix.SpecialLinearGroup (Fin 2) Qbar :=
    ⟨!![ζ, 0; 0, -ζ], by simp [Matrix.det_fin_two_of, ← pow_two, hζ]⟩
  have hs₁ : g₁.val = ζ • !![0, 1; 1, 0] := by
    ext i l
    fin_cases i <;> fin_cases l <;> simp [g₁]
  have hs₂ : g₂.val = ζ • !![1, 0; 0, -1] := by
    ext i l
    fin_cases i <;> fin_cases l <;> simp [g₂]
  have stable (g : Matrix.SpecialLinearGroup (Fin 2) Qbar) (p : Klein)
      (entries : g.val = ζ • pauli p)
      (fixed : conjugateTensor Qbar n (pauliUnit p) Y = Y) :
      binarySubstitute (2 * j) g.val (f Y) = f Y := by
    have h : binaryRepresentation (2 * j) g (f Y) = f Y := by
      rw [← equiv]
      apply congrArg f
      simpa only [conjugateTensor, conjugate_pauli_of_smul ζ hζ0 g p entries] using fixed
    have invFixed := congrArg (binaryRepresentation (2 * j) g⁻¹) h
    change (binaryRepresentation (2 * j) g⁻¹ * binaryRepresentation (2 * j) g) (f Y) = _ at invFixed
    rw [← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at invFixed
    change f Y = binarySubstitute (2 * j) (g⁻¹)⁻¹.val (f Y) at invFixed
    rwa [inv_inv, eq_comm] at invFixed
  have swap := stable g₁ (1, 0) (by rw [pauli_swap_matrix]; exact hs₁) fixedSwap
  have sign := stable g₂ (0, 1) (by rw [pauli_sign_matrix]; exact hs₂) fixedSign
  refine ⟨ζ, hζ, j, hj, f, fnz, equiv, swap, sign, fun hpos => ?_⟩
  have formNe : (f Y).val ≠ 0 := fun zero => fnz (Subtype.ext zero)
  obtain ⟨factors, hf, hp⟩ := exists_binaryFactorization (by omega : 0 < 2 * j) (f Y) formNe
  refine ⟨factors, hf, hp, fun i => ?_⟩
  exact binaryRoot_count_le_of_swap_sign (f Y) g₁ g₂ hζ0 hζ0 hs₁ hs₂
    swap sign factors hf hp (factors i) (hf i)

end Undec.SingleConstraint
