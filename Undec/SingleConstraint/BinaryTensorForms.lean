module

public import Undec.SingleConstraint.DeterminantContractions
public import Undec.SingleConstraint.BinaryForms

/-! The product of determinant linear forms identifies symmetric column tensors with binary forms. -/

@[expose] public section

open PiTensorProduct MvPolynomial
open scoped Matrix TensorProduct

namespace Undec.TraceInvariants

open SingleConstraint (BinaryForm binaryRepresentation binarySubstitution eval_binarySubstitution)

variable (K : Type*) [Field K]

/-- The linear form whose evaluation at a column is its determinant pairing. -/
noncomputable def determinantPolynomial : Column K →ₗ[K] MvPolynomial (Fin 2) K where
  toFun x := C (x 0) * X 1 - C (x 1) * X 0
  map_add' x y := by
    simp only [Pi.add_apply, map_add]
    ring
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, MvPolynomial.smul_eq_C_mul]
    ring

@[simp] theorem eval_determinantPolynomial (x z : Column K) :
    eval z (determinantPolynomial K x) = determinantDual K x z := by
  simp [determinantPolynomial]

theorem determinantPolynomial_homogeneous (x : Column K) :
    (determinantPolynomial K x).IsHomogeneous 1 :=
  (homogeneousSubmodule (Fin 2) K 1).sub_mem
    (isHomogeneous_C_mul_X (x 0) 1) (isHomogeneous_C_mul_X (x 1) 0)

/-- Multiply the determinant linear forms of the columns in a tensor product. -/
noncomputable def columnPolynomial (k : ℕ) : ColumnTensor K k →ₗ[K] MvPolynomial (Fin 2) K :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra K (Fin k) (MvPolynomial (Fin 2) K)).compLinearMap
    (fun _ => determinantPolynomial K))

@[simp] theorem columnPolynomial_tprod (k : ℕ) (A : Fin k → Column K) :
    columnPolynomial K k (tprod K A) = ∏ i, determinantPolynomial K (A i) := by
  simp only [columnPolynomial, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply]

theorem columnPolynomial_homogeneous (k : ℕ) (Y : ColumnTensor K k) :
    (columnPolynomial K k Y).IsHomogeneous k := by
  induction Y using PiTensorProduct.induction_on with
  | smul_tprod r A =>
    rw [map_smul, columnPolynomial_tprod]
    apply (homogeneousSubmodule (Fin 2) K k).smul_mem r
    simpa using IsHomogeneous.prod Finset.univ (fun i => determinantPolynomial K (A i))
      (fun _ => 1) (fun i _ => determinantPolynomial_homogeneous K (A i))
  | add Y Z hY hZ =>
    rw [map_add]
    exact hY.add hZ

/-- The product map with its target restricted to the appropriate homogeneous degree. -/
noncomputable def columnForm (k : ℕ) : ColumnTensor K k →ₗ[K] BinaryForm K k :=
  (columnPolynomial K k).codRestrict _ (columnPolynomial_homogeneous K k)

@[simp] theorem columnForm_val (k : ℕ) (Y : ColumnTensor K k) :
    (columnForm K k Y).val = columnPolynomial K k Y := rfl

private theorem specialStandard_inverse (g : Matrix.SpecialLinearGroup (Fin 2) K) (z : Column K) :
    specialStandard K g (specialStandard K g⁻¹ z) = z := by
  change (TauCeti.stdRep K 2 (Matrix.SpecialLinearGroup.toGL g) *
    TauCeti.stdRep K 2 (Matrix.SpecialLinearGroup.toGL g⁻¹)) z = z
  rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, Module.End.one_apply]

/-- The product of determinant linear forms intertwines column and substitution actions. -/
theorem columnForm_special [Infinite K] (k : ℕ) (g : Matrix.SpecialLinearGroup (Fin 2) K)
    (Y : ColumnTensor K k) :
    columnForm K k (specialColumns K k g Y) = binaryRepresentation k g (columnForm K k Y) := by
  have eq : (columnForm K k).comp (specialColumns K k g) =
      (binaryRepresentation k g).comp (columnForm K k) := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro A
    apply Subtype.ext
    change columnPolynomial K k (specialColumns K k g (tprod K A)) =
      binarySubstitution K g⁻¹.val (columnPolynomial K k (tprod K A))
    simp only [specialColumns, map_tprod, columnPolynomial_tprod]
    apply MvPolynomial.funext
    intro z
    rw [eval_binarySubstitution, map_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [eval_determinantPolynomial, eval_determinantPolynomial]
    have h := determinantDual_special K g (A i) (specialStandard K g⁻¹ z)
    rw [specialStandard_inverse] at h
    simpa only [specialStandard, TauCeti.stdRep_apply_apply,
      Matrix.SpecialLinearGroup.coe_GL_coe_matrix] using h
  exact LinearMap.congr_fun eq Y

/-- The tensor product of determinant pairings identifies a column tensor with a functional. -/
noncomputable def columnPairing (k : ℕ) : ColumnTensor K k ≃ₗ[K] Module.Dual K (ColumnTensor K k) :=
  (PiTensorProduct.congr fun _ : Fin k => determinantDualEquiv K).trans PiTensorProduct.dualDistribEquiv

@[simp] theorem columnPairing_tprod (k : ℕ) (A B : Fin k → Column K) :
    columnPairing K k (tprod K A) (tprod K B) = ∏ i, determinantDual K (A i) (B i) := by
  simp only [columnPairing, LinearEquiv.trans_apply, PiTensorProduct.congr_tprod]
  exact PiTensorProduct.dualDistrib_apply (fun i => determinantDual K (A i)) B

private theorem columnPairing_permute (k : ℕ) (σ : Equiv.Perm (Fin k)) (Y Z : ColumnTensor K k) :
    columnPairing K k (columnPermutation K k σ Y) (columnPermutation K k σ Z) = columnPairing K k Y Z := by
  let ρ := columnPermutation K k σ
  have eq : (columnPairing K k).toLinearMap.compl₁₂ ρ ρ = (columnPairing K k).toLinearMap := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro A
    change (columnPairing K k (ρ (tprod K A))).comp ρ = columnPairing K k (tprod K A)
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro B
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, ρ,
      columnPermutation_tprod, columnPairing_tprod]
    exact Equiv.prod_comp σ.symm (fun i => determinantDual K (A i) (B i))
  exact LinearMap.congr_fun (LinearMap.congr_fun eq Y) Z

private theorem columnPairing_const (k : ℕ) (Y : ColumnTensor K k) (x : Column K) :
    columnPairing K k Y (tprod K fun _ => x) = eval x (columnPolynomial K k Y) := by
  have eq : (LinearMap.applyₗ (tprod K (fun _ : Fin k => x))).comp (columnPairing K k).toLinearMap =
      (MvPolynomial.aeval x).toLinearMap.comp (columnPolynomial K k) := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro A
    change columnPairing K k (tprod K A) (tprod K fun _ => x) =
      eval x (columnPolynomial K k (tprod K A))
    simp only [columnPairing_tprod, columnPolynomial_tprod, map_prod, eval_determinantPolynomial]
  exact LinearMap.congr_fun eq Y

/-- A nonzero symmetric tensor gives a nonzero binary form in characteristic zero. -/
theorem columnForm_ne_zero_of_symmetric [CharZero K] (k : ℕ) (Y : ColumnTensor K k) (hne : Y ≠ 0)
    (hsym : ∀ σ : Equiv.Perm (Fin k), columnPermutation K k σ Y = Y) : columnForm K k Y ≠ 0 := by
  intro h
  have hp : columnPolynomial K k Y = 0 := congrArg Subtype.val h
  let pairing := columnPairing K k Y
  let S := ∑ σ : Equiv.Perm (Fin k), columnPermutation K k σ
  have hS : LinearMap.range S ≤ LinearMap.ker pairing := by
    rw [show LinearMap.range S = Submodule.span K (Set.range fun x : Column K => tprod K (fun _ => x)) from
      PiTensorProduct.range_sum_reindexRepresentation (by simp [Nat.factorial_ne_zero])]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    change tprod K (fun _ : Fin k => x) ∈ LinearMap.ker pairing
    rw [LinearMap.mem_ker]
    change columnPairing K k Y (tprod K (fun _ => x)) = 0
    rw [columnPairing_const, hp, map_zero]
  apply hne ((columnPairing K k).injective ?_)
  rw [map_zero]
  apply LinearMap.ext
  intro Z
  have hz : pairing (S Z) = 0 := hS ⟨Z, rfl⟩
  have hperm (σ : Equiv.Perm (Fin k)) : pairing (columnPermutation K k σ Z) = pairing Z := by
    have eq := columnPairing_permute K k σ Y Z
    rwa [hsym σ] at eq
  simp only [S, LinearMap.sum_apply, map_sum, hperm, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))

/-- A nonzero matrix tensor has a nonzero equivariant image in an even degree of binary forms. -/
theorem exists_binaryForm_of_nonzero [CharZero K] (n : ℕ) (Y : MatrixTensor K 2 n) (hne : Y ≠ 0) :
    ∃ j ≤ n, ∃ f : MatrixTensor K 2 n →ₗ[K] BinaryForm K (2 * j), f Y ≠ 0 ∧
      ∀ (g : Matrix.SpecialLinearGroup (Fin 2) K) X,
        f (conjugateTensor K n (Matrix.SpecialLinearGroup.toGL g) X) = binaryRepresentation (2 * j) g (f X) := by
  let e := PiTensorProduct.reindex K (fun _ : Fin (n * 2) => Column K) (finCongr (Nat.mul_comm n 2))
  let E := (matrixColumns K n).trans e
  have Enz : E Y ≠ 0 := fun h => hne (E.injective (h.trans (map_zero E).symm))
  obtain ⟨j, hj, f, fnz, fsym, fequiv⟩ := exists_nonzero_symmetric_contraction K n (E Y) Enz
  refine ⟨j, hj, (columnForm K (2 * j)).comp (f.comp E.toLinearMap),
    columnForm_ne_zero_of_symmetric K (2 * j) (f (E Y)) fnz fsym, ?_⟩
  intro g X
  have he : E (conjugateTensor K n (Matrix.SpecialLinearGroup.toGL g) X) = specialColumns K (2 * n) g (E X) := by
    simp only [E, LinearEquiv.trans_apply, matrixColumns_special]
    exact (PiTensorProduct.map_reindex (fun _ : Fin (n * 2) => specialStandard K g)
      (finCongr (Nat.mul_comm n 2)) (matrixColumns K n X)).symm
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he, fequiv, columnForm_special]

end Undec.TraceInvariants
