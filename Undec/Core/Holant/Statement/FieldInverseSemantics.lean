module

public import Undec.Core.Holant.Statement.FieldArithmeticProgram
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Tactic

/-!
# Cramer semantics for inversion in a fixed presented field

Left multiplication by a nonzero field value is injective. Its rational
coordinate matrix therefore has nonzero determinant. Cramer's rule then
identifies every inverse coordinate as a ratio of two determinants.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open Matrix

/-- Rational matrix of left multiplication by a field value. -/
noncomputable def Presentation.leftMulMatrix
    {d : ℕ} (P : Presentation d)
    (value : P.K) :
    Matrix (Fin P.dimension)
      (Fin P.dimension) ℚ :=
  fun row column =>
    P.mulCoeff value row column

/-- Matrix-vector multiplication agrees with field multiplication under
the rational-coordinate equivalence. -/
theorem Presentation.leftMulMatrix_mulVec
    {d : ℕ} (P : Presentation d)
    (value : P.K)
    (vector : Fin P.dimension → ℚ) :
    P.leftMulMatrix value *ᵥ vector =
      P.coordinates
        (value * P.coordinates.symm vector) := by
  funext row
  have h :=
    P.coordinates_mul value
      (P.coordinates.symm vector) row
  simpa [Presentation.leftMulMatrix,
    Matrix.mulVec, dotProduct, mul_comm] using
    h.symm

/-- The multiplication matrix is injective when its multiplier is
nonzero. -/
theorem Presentation.leftMulMatrix_injective
    {d : ℕ} (P : Presentation d)
    (value : P.K) (hvalue : value ≠ 0) :
    Function.Injective
      (P.leftMulMatrix value).mulVec := by
  intro left right heq
  rw [P.leftMulMatrix_mulVec,
    P.leftMulMatrix_mulVec] at heq
  have hfield := P.coordinates.injective heq
  exact P.coordinates.symm.injective
    (mul_left_cancel₀ hvalue hfield)

/-- A nonzero field value gives a nonzero determinant over the rational
coordinate field. -/
theorem Presentation.leftMulMatrix_det_ne_zero
    {d : ℕ} (P : Presentation d)
    (value : P.K) (hvalue : value ≠ 0) :
    (P.leftMulMatrix value).det ≠ 0 := by
  classical
  have hunit :
      IsUnit (P.leftMulMatrix value) :=
    Matrix.mulVec_injective_iff_isUnit.mp
      (P.leftMulMatrix_injective value hvalue)
  have hunitDet :=
    (Matrix.isUnit_iff_isUnit_det
      (P.leftMulMatrix value)).mp hunit
  exact (isUnit_iff_ne_zero).mp hunitDet

/-- The coordinate dimension is positive because the presented field has
distinct zero and one. -/
theorem Presentation.dimension_pos
    {d : ℕ} (P : Presentation d) :
    0 < P.dimension := by
  by_contra h
  have hzero : P.dimension = 0 := by omega
  have heq :
      P.coordinates (0 : P.K) =
        P.coordinates (1 : P.K) := by
    funext index
    exact Fin.elim0 (hzero ▸ index)
  have hfield := P.coordinates.injective heq
  exact zero_ne_one hfield

@[simp] theorem Presentation.leftMulMatrix_zero
    {d : ℕ} (P : Presentation d) :
    P.leftMulMatrix (0 : P.K) = 0 := by
  ext row column
  simp [Presentation.leftMulMatrix,
    Presentation.mulCoeff]

theorem Presentation.leftMulMatrix_det_zero
    {d : ℕ} (P : Presentation d) :
    (P.leftMulMatrix (0 : P.K)).det = 0 := by
  classical
  letI : Nonempty (Fin P.dimension) :=
    ⟨⟨0, P.dimension_pos⟩⟩
  simp

/-- Cramer's numerator is the determinant times the inverse coordinate
when the field value is nonzero. -/
theorem Presentation.cramer_inverse_coordinates
    {d : ℕ} (P : Presentation d)
    (value : P.K) (hvalue : value ≠ 0) :
    (P.leftMulMatrix value).cramer
        (P.coordinates 1) =
      (P.leftMulMatrix value).det •
        P.coordinates value⁻¹ := by
  let matrix := P.leftMulMatrix value
  have heq :
      matrix *ᵥ P.coordinates value⁻¹ =
        P.coordinates 1 := by
    calc
      matrix *ᵥ P.coordinates value⁻¹ =
          P.coordinates
            (value * P.coordinates.symm
              (P.coordinates value⁻¹)) :=
        P.leftMulMatrix_mulVec value _
      _ = P.coordinates 1 := by
        simp [mul_inv_cancel₀ hvalue]
  symm
  calc
    matrix.det • P.coordinates value⁻¹ =
        (matrix.adjugate * matrix) *ᵥ
          P.coordinates value⁻¹ := by
      rw [Matrix.adjugate_mul,
        Matrix.smul_mulVec,
        Matrix.one_mulVec]
    _ = matrix.adjugate *ᵥ
          (matrix *ᵥ P.coordinates value⁻¹) :=
      (Matrix.mulVec_mulVec _ _ _).symm
    _ = matrix.adjugate *ᵥ P.coordinates 1 := by
      rw [heq]
    _ = matrix.cramer (P.coordinates 1) :=
      (Matrix.cramer_eq_adjugate_mulVec _ _).symm

/-- Every inverse coordinate is a Cramer determinant divided by the
determinant of the multiplication matrix. -/
theorem Presentation.inverse_coordinate_eq_cramer_div_det
    {d : ℕ} (P : Presentation d)
    (value : P.K) (hvalue : value ≠ 0)
    (index : Fin P.dimension) :
    P.coordinates value⁻¹ index =
      ((P.leftMulMatrix value).cramer
        (P.coordinates 1) index) /
        (P.leftMulMatrix value).det := by
  have hdet :=
    P.leftMulMatrix_det_ne_zero value hvalue
  have hcramer :=
    congrFun (P.cramer_inverse_coordinates
      value hvalue) index
  simp only [Pi.smul_apply, smul_eq_mul] at hcramer
  rw [hcramer]
  exact (mul_div_cancel_left₀ _ hdet).symm

end Undec.Core.Holant.Statement
