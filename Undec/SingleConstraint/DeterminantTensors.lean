module

public import Undec.SingleConstraint.TraceInvariantsRestitution
public import Mathlib.LinearAlgebra.Contraction

/-! The determinant identifies matrices with pairs of columns as `SL₂` modules. -/

@[expose] public section

open scoped Matrix TensorProduct
open PiTensorProduct TensorProduct

namespace Undec.TraceInvariants

variable (K : Type*) [Field K]

abbrev Column := Fin 2 → K
abbrev ColumnTensor (k : ℕ) := VectorTensor K 2 k

/-- Determinant pairing on two columns. -/
def determinantDual : Column K →ₗ[K] Module.Dual K (Column K) where
  toFun x :=
    { toFun := fun y => x 0 * y 1 - x 1 * y 0
      map_add' := fun y z => by simp [mul_add]; ring
      map_smul' := fun c y => by simp [smul_eq_mul]; ring }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change (x 0 + y 0) * z 1 - (x 1 + y 1) * z 0 =
      (x 0 * z 1 - x 1 * z 0) + (y 0 * z 1 - y 1 * z 0)
    ring
  map_smul' c x := by
    apply LinearMap.ext
    intro y
    change (c * x 0) * y 1 - (c * x 1) * y 0 = c * (x 0 * y 1 - x 1 * y 0)
    ring

@[simp] theorem determinantDual_apply (x y : Column K) :
    determinantDual K x y = x 0 * y 1 - x 1 * y 0 := rfl

theorem determinantDual_injective : Function.Injective (determinantDual K) := by
  intro x y h
  have h₀ := LinearMap.congr_fun h ![0, 1]
  have h₁ := LinearMap.congr_fun h ![1, 0]
  funext i
  fin_cases i
  · change x 0 = y 0
    simpa only [determinantDual_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, mul_one, sub_zero] using h₀
  · change x 1 = y 1
    simpa only [determinantDual_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, mul_one, zero_sub, neg_inj] using h₁

/-- The determinant pairing with a column identifies it with a covector. -/
noncomputable def determinantDualEquiv : Column K ≃ₗ[K] Module.Dual K (Column K) :=
  (determinantDual K).linearEquivOfInjective (determinantDual_injective K) Subspace.dual_finrank_eq.symm

/-- Juxtapose two finite tensor powers. -/
def appendTensorEquiv (V : Type*) [AddCommMonoid V] [Module K V] (k l : ℕ) :
    (⨂[K] _ : Fin k, V) ⊗[K] (⨂[K] _ : Fin l, V) ≃ₗ[K] (⨂[K] _ : Fin (k + l), V) :=
  (PiTensorProduct.tmulEquiv K V).trans (PiTensorProduct.reindex K (fun _ => V) finSumFinEquiv)

@[simp] theorem appendTensorEquiv_symm_tprod {V : Type*} [AddCommMonoid V] [Module K V]
    {k l : ℕ} (A : Fin (k + l) → V) : (appendTensorEquiv K V k l).symm (tprod K A) =
      tprod K (A ∘ Fin.castAdd l) ⊗ₜ[K] tprod K (A ∘ Fin.natAdd k) := by
  simp only [appendTensorEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    PiTensorProduct.reindex_symm, PiTensorProduct.reindex_tprod, Equiv.symm_symm,
    PiTensorProduct.tmulEquiv_symm_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  rfl

/-- The two-fold tensor power, viewed as a binary tensor product. -/
def columnTensorPair : ColumnTensor K 2 ≃ₗ[K] Column K ⊗[K] Column K :=
  let e := PiTensorProduct.subsingletonEquiv (R := K) (s := fun _ : Fin 1 => Column K) 0
  (appendTensorEquiv K (Column K) 1 1).symm.trans (TensorProduct.congr e e)

@[simp] theorem columnTensorPair_tprod (A : Fin 2 → Column K) :
    columnTensorPair K (tprod K A) = A 0 ⊗ₜ[K] A 1 := by
  have he := appendTensorEquiv_symm_tprod K (k := 1) (l := 1) A
  simp only [columnTensorPair, LinearEquiv.trans_apply, he, TensorProduct.congr_tmul,
    subsingletonEquiv_apply_tprod, Function.comp_apply]
  rfl

/-- The pair `x ⊗ y` acts on `z` by `det(y,z) • x`. -/
noncomputable def columnPairEnd : ColumnTensor K 2 ≃ₗ[K] Module.End K (Column K) :=
  (columnTensorPair K).trans
    ((TensorProduct.comm K (Column K) (Column K)).trans
      ((TensorProduct.congr (determinantDualEquiv K) (LinearEquiv.refl K (Column K))).trans
        (dualTensorHomEquiv K (Column K) (Column K))))

@[simp] theorem columnPairEnd_tprod (A : Fin 2 → Column K) (z : Column K) :
    columnPairEnd K (tprod K A) z = determinantDual K (A 1) z • A 0 := by
  simp only [columnPairEnd, LinearEquiv.trans_apply, columnTensorPair_tprod,
    TensorProduct.congr_tmul, TensorProduct.comm_tmul, LinearEquiv.refl_apply]
  rfl

/-- The defining column action of a determinant-one matrix. -/
def specialStandard (g : Matrix.SpecialLinearGroup (Fin 2) K) : Module.End K (Column K) :=
  TauCeti.stdRep K 2 (Matrix.SpecialLinearGroup.toGL g)

/-- The column tensor power action of a determinant-one matrix. -/
noncomputable def specialColumns (k : ℕ) (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    ColumnTensor K k →ₗ[K] ColumnTensor K k :=
  PiTensorProduct.map (fun _ : Fin k => specialStandard K g)

/-- The determinant pairing is invariant under determinant-one matrices. -/
theorem determinantDual_special (g : Matrix.SpecialLinearGroup (Fin 2) K) (x y : Column K) :
    determinantDual K (specialStandard K g x) (specialStandard K g y) = determinantDual K x y := by
  let a : Matrix (Fin 2) (Fin 2) K := g.val
  have hdet : a 0 0 * a 1 1 - a 0 1 * a 1 0 = 1 := (Matrix.det_fin_two a).symm.trans g.property
  simp only [determinantDual_apply, specialStandard, TauCeti.stdRep_apply_apply,
    Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  change (a 0 0 * x 0 + a 0 1 * x 1) * (a 1 0 * y 0 + a 1 1 * y 1) -
    (a 1 0 * x 0 + a 1 1 * x 1) * (a 0 0 * y 0 + a 0 1 * y 1) = _
  calc
    _ = (a 0 0 * a 1 1 - a 0 1 * a 1 0) * (x 0 * y 1 - x 1 * y 0) := by ring
    _ = _ := by rw [hdet, one_mul]

/-- The column-pair equivalence transports the determinant-one action to conjugation. -/
theorem columnPairEnd_special (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    (columnPairEnd K).toLinearMap.comp (specialColumns K 2 g) =
      (conjugate K (Matrix.SpecialLinearGroup.toGL g)).comp (columnPairEnd K).toLinearMap := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro A
  apply LinearMap.ext
  intro z
  let h := Matrix.SpecialLinearGroup.toGL g
  let inv := TauCeti.stdRep K 2 h⁻¹
  have hinv : specialStandard K g (inv z) = z := by
    change (TauCeti.stdRep K 2 h * TauCeti.stdRep K 2 h⁻¹) z = z
    rw [← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have hd : determinantDual K (specialStandard K g (A 1)) z = determinantDual K (A 1) (inv z) := by
    have eq := determinantDual_special K g (A 1) (inv z)
    rw [hinv] at eq
    exact eq
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    specialColumns, map_tprod, columnPairEnd_tprod, conjugate, sandwich_apply, Module.End.mul_apply,
    LinearMap.map_smul]
  change determinantDual K (specialStandard K g (A 1)) z • specialStandard K g (A 0) =
    determinantDual K (A 1) (inv z) • specialStandard K g (A 0)
  rw [hd]

/-- Flatten a tensor of matrices to the corresponding tensor of column pairs. -/
noncomputable def matrixColumns (k : ℕ) : MatrixTensor K 2 k ≃ₗ[K] ColumnTensor K (k * 2) :=
  (PiTensorProduct.congr (fun _ : Fin k => (columnPairEnd K).symm)).trans (regroup K (Column K) k 2).symm

private theorem columnPairEnd_inverse_special (g : Matrix.SpecialLinearGroup (Fin 2) K)
    (A : Module.End K (Column K)) :
    (columnPairEnd K).symm (conjugate K (Matrix.SpecialLinearGroup.toGL g) A) =
      specialColumns K 2 g ((columnPairEnd K).symm A) := by
  apply (columnPairEnd K).injective
  have h := LinearMap.congr_fun (columnPairEnd_special K g) ((columnPairEnd K).symm A)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using h.symm

private theorem regroup_special (k l : ℕ) (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    (regroup K (Column K) k l).toLinearMap.comp (specialColumns K (k * l) g) =
      (PiTensorProduct.map fun _ : Fin k => specialColumns K l g).comp (regroup K (Column K) k l).toLinearMap := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro A
  simp only [specialColumns, LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    map_tprod, regroup_tprod]

/-- The matrix-to-column tensor isomorphism intertwines the determinant-one action. -/
theorem matrixColumns_special (k : ℕ) (g : Matrix.SpecialLinearGroup (Fin 2) K)
    (Y : MatrixTensor K 2 k) :
    matrixColumns K k (conjugateTensor K k (Matrix.SpecialLinearGroup.toGL g) Y) =
      specialColumns K (k * 2) g (matrixColumns K k Y) := by
  let E := regroup K (Column K) k 2
  let f := PiTensorProduct.congr (fun _ : Fin k => (columnPairEnd K).symm)
  apply E.injective
  have h := LinearMap.congr_fun (regroup_special K k 2 g) (matrixColumns K k Y)
  have hf : f.toLinearMap.comp (conjugateTensor K k (Matrix.SpecialLinearGroup.toGL g)) =
      (PiTensorProduct.map fun _ : Fin k => specialColumns K 2 g).comp f.toLinearMap := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro A
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      conjugateTensor_tprod, f, PiTensorProduct.congr_tprod, map_tprod, columnPairEnd_inverse_special]
  have hY := LinearMap.congr_fun hf Y
  have hmatrix (X : MatrixTensor K 2 k) : E (matrixColumns K k X) = f X := by
    simp only [matrixColumns, LinearEquiv.trans_apply, E, f, LinearEquiv.apply_symm_apply]
  rw [hmatrix]
  change f (conjugateTensor K k (Matrix.SpecialLinearGroup.toGL g) Y) =
    (PiTensorProduct.map fun _ : Fin k => specialColumns K 2 g) (f Y) at hY
  change E (specialColumns K (k * 2) g (matrixColumns K k Y)) =
    (PiTensorProduct.map fun _ : Fin k => specialColumns K 2 g) (E (matrixColumns K k Y)) at h
  rw [hmatrix] at h
  exact hY.trans h.symm

end Undec.TraceInvariants
