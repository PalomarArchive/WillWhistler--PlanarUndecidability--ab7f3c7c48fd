module

public import Undec.SingleConstraint.TwistedRouting
public import Undec.SingleConstraint.TraceInvariants

/-! The change from a balanced four-value tensor to a tensor of matrices. -/

@[expose] public section

namespace Undec.SingleConstraint

open scoped BigOperators TensorProduct
open Module

local notation "V" => (Fin 2 → Qbar)
local notation "M" => Matrix (Fin 2) (Fin 2) Qbar

theorem pauliSign_ne_zero (g h : Klein) : pauliSign g h ≠ 0 := by
  intro zero
  have h := pauliSign_squared g h
  simp [zero] at h

theorem trace_pauli_pair (g h : Klein) :
    Matrix.trace (pauli g * pauli h) = if g = h then (pauliSign g g : Qbar) * 2 else 0 := by
  rw [pauli_mul, Matrix.trace_smul, pauli_trace]
  by_cases same : g = h
  · simp [same, klein_add_self, smul_eq_mul]
  · have nonzero : g + h ≠ 0 := fun zero => same (add_left_cancel (zero.trans (klein_add_self g).symm)).symm
    simp [same, nonzero]

private theorem pauli_independent : LinearIndependent Qbar (pauli ∘ kleinNumber) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro coeff zero i
  have h := congrArg (fun A : M => Matrix.trace (A * pauli (kleinNumber i))) zero
  simp only [Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, zero_mul,
    Matrix.trace_zero, Function.comp_apply, trace_pauli_pair, kleinNumber.injective.eq_iff, smul_eq_mul, mul_ite, mul_zero] at h
  have hz : coeff i * ((pauliSign (kleinNumber i) (kleinNumber i) : Qbar) * 2) = 0 := by simpa using h
  exact (mul_eq_zero.mp hz).resolve_right (mul_ne_zero (Int.cast_ne_zero.mpr (pauliSign_ne_zero _ _)) (by norm_num))

/-- The Pauli basis of degree-labelled endomorphisms of the two-dimensional space. -/
@[no_expose] noncomputable def pauliBasis : Module.Basis (Fin 4) Qbar (Module.End Qbar V) :=
  (Module.Basis.mk pauli_independent (pauli_independent.span_eq_top_of_card_eq_finrank' (by
    simp [Module.finrank_matrix])).ge).map Matrix.toLinAlgEquiv'.toLinearEquiv

theorem pauliBasis_apply (i : Fin 4) : pauliBasis i = Matrix.toLinAlgEquiv' (pauli (kleinNumber i)) := by
  simp [pauliBasis]

noncomputable def pauliTensorBasis (n : ℕ) :
    Module.Basis (FourTuple n) Qbar (TraceInvariants.MatrixTensor Qbar 2 n) :=
  Basis.piTensorProduct fun _ => pauliBasis

/-- The signed Fourier coefficients, interpreted in the Pauli tensor basis. -/
noncomputable def flatTensor (F : Signature Qbar 4) : TraceInvariants.MatrixTensor Qbar 2 F.arity :=
  (pauliTensorBasis F.arity).equivFun.symm fun a => kleinLettering.coefficient F a * twistPhase a

theorem flatTensor_expansion (F : Signature Qbar 4) : flatTensor F =
    ∑ a : FourTuple F.arity, (kleinLettering.coefficient F a * twistPhase a) •
      PiTensorProduct.tprod Qbar (fun i => pauliBasis (a i)) := by
  simp [flatTensor, Module.Basis.equivFun_symm_apply, pauliTensorBasis]

theorem flatTensor_nonzero (F : Signature Qbar 4) (nonzero : F.table ≠ 0) : flatTensor F ≠ 0 := by
  intro h
  have coeffZero := congrArg (pauliTensorBasis F.arity).equivFun h
  simp only [flatTensor, LinearEquiv.apply_symm_apply, map_zero] at coeffZero
  apply nonzero
  funext x
  rw [kleinLettering.tensor_expansion]
  apply Finset.sum_eq_zero
  intro a _
  have hc : kleinLettering.coefficient F a * twistPhase a = 0 := congrFun coeffZero a
  have nonzeroPhase : twistPhase a ≠ 0 := by
    intro zero
    have eq := twistPhase_squared a
    simp [zero] at eq
  simp [(mul_eq_zero.mp hc).resolve_right nonzeroPhase]

private theorem pauli_commutation (g h : Klein) :
    pauli g * pauli h = (crossingSign g h : Qbar) • (pauli h * pauli g) := by
  rw [pauli_mul, pauli_mul, add_comm h g, smul_smul, ← Int.cast_mul, crossingSign_factor,
    mul_assoc, pauliSign_squared, mul_one]

theorem pauliBasis_conjugate (g : Klein) (i : Fin 4) :
    TraceInvariants.conjugate Qbar (pauliUnit g) (pauliBasis i) =
      (crossingSign g (kleinNumber i) : Qbar) • pauliBasis i := by
  rw [TraceInvariants.conjugate, TraceInvariants.sandwich_apply, pauliBasis_apply]
  have stdRep_eq (u : Matrix.GeneralLinearGroup (Fin 2) Qbar) :
      TauCeti.stdRep Qbar 2 u = Matrix.toLinAlgEquiv' (u : M) := by
    apply LinearMap.ext
    intro x
    rw [TauCeti.stdRep_apply_apply, Matrix.toLinAlgEquiv'_apply]
  simp only [stdRep_eq]
  change Matrix.toLinAlgEquiv' (pauli g) * Matrix.toLinAlgEquiv' (pauli (kleinNumber i)) *
      Matrix.toLinAlgEquiv' ((pauliUnit g)⁻¹).val = _
  rw [← map_mul, ← map_mul, pauli_commutation g (kleinNumber i), Matrix.smul_mul, mul_assoc]
  change Matrix.toLinAlgEquiv'
    ((crossingSign g (kleinNumber i) : Qbar) • (pauli (kleinNumber i) * ((pauliUnit g).val * ((pauliUnit g)⁻¹).val))) = _
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one, map_smul]

private theorem crossingSign_prod (g : Klein) (xs : List Klein) :
    (xs.map fun h => crossingSign g h).prod = crossingSign g xs.sum := by
  induction xs with
  | nil => simp [crossingSign, binarySign]
  | cons h xs ih => simp [ih, crossingSign_add_right]

/-- Balance in the Klein labels is the Pauli conjugation symmetry. -/
theorem flatTensor_fixed (F : Signature Qbar 4)
    (balanced : ∀ a, kleinLettering.coefficient F a ≠ 0 → totalKleinDegree a = 0) (g : Klein) :
    TraceInvariants.conjugateTensor Qbar F.arity (pauliUnit g) (flatTensor F) = flatTensor F := by
  classical
  rw [flatTensor_expansion, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_smul, TraceInvariants.conjugateTensor_tprod]
  by_cases zero : kleinLettering.coefficient F a = 0
  · simp [zero]
  · simp_rw [pauliBasis_conjugate]
    rw [MultilinearMap.map_smul_univ]
    have product : (∏ i, (crossingSign g (kleinNumber (a i)) : Qbar)) = 1 := by
      rw [← Int.cast_prod, ← Fin.prod_ofFn]
      have terms : List.ofFn (fun i => crossingSign g (kleinNumber (a i))) =
          (List.ofFn (kleinNumber ∘ a)).map (crossingSign g) := List.ofFn_comp' _ _
      rw [terms, crossingSign_prod, show (List.ofFn (kleinNumber ∘ a)).sum = 0 from balanced a zero]
      simp [crossingSign, binarySign]
    rw [product, one_smul]

/-- The trace of a Pauli word vanishes unless its total degree is zero. -/
theorem trace_pauliBasis_word {n : ℕ} (a : FourTuple n) :
    LinearMap.trace Qbar V (List.ofFn fun i => pauliBasis (a i)).prod =
      if totalKleinDegree a = 0 then 2 * twistPhase a else 0 := by
  simp_rw [pauliBasis_apply]
  rw [List.ofFn_comp' (fun i => pauli (kleinNumber (a i))) Matrix.toLinAlgEquiv', ← map_list_prod]
  change LinearMap.trace Qbar V (Matrix.toLin' (List.ofFn fun i => pauli (kleinNumber (a i))).prod) = _
  rw [Matrix.trace_toLin'_eq, List.ofFn_comp' (fun i => kleinNumber (a i)) pauli, pauli_word, Matrix.trace_smul, pauli_trace]
  change twistPhase a • (if totalKleinDegree a = 0 then 2 else 0) = _
  by_cases zero : totalKleinDegree a = 0 <;> simp [zero, smul_eq_mul, mul_comm]

end Undec.SingleConstraint
