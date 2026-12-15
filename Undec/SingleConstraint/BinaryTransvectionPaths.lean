module

public import Undec.SingleConstraint.PolynomialPaths

/-! The relation between the infinitesimal action and unipotent substitution. -/

@[expose] public section

namespace Undec.SingleConstraint

open MvPolynomial Matrix Matrix.SpecialLinearGroup
open scoped BigOperators Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type} [Field K] {n : ℕ}

private noncomputable def affineCoefficient (r : ℕ) : MvPolynomial (Fin 2) K →ₗ[K] K :=
  (Polynomial.lcoeff K r).comp (binaryAffine K).toLinearMap

private noncomputable def binaryTransvectionPath (p : BinaryForm K n) (i j : Fin 2)
    (r : Fin (n + 1)) : Polynomial K :=
  mapPolynomialCoefficients (affineCoefficient r) (matrixPath (-(Matrix.single i j (1 : K))) p.val)

private theorem binaryTransvectionPath_eval (p : BinaryForm K n) {i j : Fin 2} (h : i ≠ j)
    (r : Fin (n + 1)) (t : K) :
    (binaryTransvectionPath p i j r).eval t =
      binaryCoefficients n (binaryRepresentation n (SpecialLinearGroup.transvection h t)⁻¹ p) r := by
  unfold binaryTransvectionPath
  have evalCoeffs := aeval_mapPolynomialCoefficients (affineCoefficient (K := K) r)
    (matrixPath (-(Matrix.single i j (1 : K))) p.val) t
  rw [Algebra.algebraMap_self_apply, MvPolynomial.algebraMap_eq] at evalCoeffs
  rw [evalCoeffs, aeval_matrixPath]
  have matrix : (1 : Matrix (Fin 2) (Fin 2) K) - t • (-Matrix.single i j 1) =
      (SpecialLinearGroup.transvection h t).val := by
    rw [smul_neg, sub_neg_eq_add, Matrix.smul_single, smul_eq_mul, mul_one]
    rfl
  rw [matrix]
  change affineCoefficient r (binarySubstitution K (SpecialLinearGroup.transvection h t).val p.val) =
    binaryCoefficients n (binarySubstitute n ((SpecialLinearGroup.transvection h t)⁻¹)⁻¹.val p) r
  rw [inv_inv]
  rfl

private theorem binaryTransvectionPath_base (p : BinaryForm K n) (i j : Fin 2) (r : Fin (n + 1)) :
    (binaryTransvectionPath p i j r).coeff 0 = binaryCoefficients n p r := by
  simp only [binaryTransvectionPath, coeff_mapPolynomialCoefficients, coeff_zero_matrixPath]
  rfl

private theorem binaryTransvectionPath_first (p : BinaryForm K n) (i j : Fin 2) (r : Fin (n + 1)) :
    (binaryTransvectionPath p i j r).coeff 1 =
      -((binaryCoefficientLieMatrix n (Matrix.single i j 1)) *ᵥ binaryCoefficients n p) r := by
  rw [binaryTransvectionPath, coeff_mapPolynomialCoefficients, coeff_one_matrixPath, map_neg,
    Derivation.neg_apply, map_neg, binaryCoefficientLieMatrix_mulVec]
  rfl

/-- The polynomial obtained by evaluating a function along a unipotent orbit. -/
@[no_expose] noncomputable def polynomialTransvectionPath (q : MvPolynomial (Fin (n + 1)) K)
    (p : BinaryForm K n) (i j : Fin 2) : Polynomial K :=
  aeval (binaryTransvectionPath p i j) q

theorem polynomialTransvectionPath_eval (q : MvPolynomial (Fin (n + 1)) K)
    (p : BinaryForm K n) {i j : Fin 2} (h : i ≠ j) (t : K) :
    (polynomialTransvectionPath q p i j).eval t =
      aeval (binaryCoefficients n (binaryRepresentation n (SpecialLinearGroup.transvection h t)⁻¹ p)) q := by
  change Polynomial.aeval t (aeval (binaryTransvectionPath p i j) q) = _
  rw [comp_aeval_apply]
  have reads : (fun r => Polynomial.aeval t (binaryTransvectionPath p i j r)) =
      binaryCoefficients n (binaryRepresentation n (SpecialLinearGroup.transvection h t)⁻¹ p) :=
    funext (fun r => binaryTransvectionPath_eval p h r t)
  rw [reads]

theorem polynomialTransvectionPath_first (q : MvPolynomial (Fin (n + 1)) K)
    (p : BinaryForm K n) (i j : Fin 2) :
    (polynomialTransvectionPath q p i j).coeff 1 = aeval (binaryCoefficients n p)
      (matrixDerivation (binaryCoefficientLieMatrix n (Matrix.single i j 1)) q) :=
  coeff_one_aeval_of_matrixDerivation _ _ _ (binaryTransvectionPath_base p i j)
    (binaryTransvectionPath_first p i j) q

private theorem polynomialTransvectionPath_translate [Infinite K] (q : MvPolynomial (Fin (n + 1)) K)
    (p : BinaryForm K n) {i j : Fin 2} (h : i ≠ j) (t : K) :
    Polynomial.taylor t (polynomialTransvectionPath q p i j) =
      polynomialTransvectionPath q (binaryRepresentation n (SpecialLinearGroup.transvection h t)⁻¹ p) i j := by
  apply sub_eq_zero.mp
  apply Polynomial.zero_of_eval_zero
  intro s
  rw [Polynomial.eval_sub, sub_eq_zero, Polynomial.taylor_apply, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, polynomialTransvectionPath_eval q p h,
    polynomialTransvectionPath_eval q _ h]
  have same : (SpecialLinearGroup.transvection h (s + t))⁻¹ =
      (SpecialLinearGroup.transvection h s)⁻¹ * (SpecialLinearGroup.transvection h t)⁻¹ := by
    rw [add_comm, transvection_add, _root_.mul_inv_rev]
  rw [same, map_mul, Module.End.mul_apply]

/-- A polynomial killed by a transvection's infinitesimal action is
unchanged by that transvection with every parameter. -/
theorem eval_transvection_eq_of_matrixDerivation_zero [CharZero K]
    (q : MvPolynomial (Fin (n + 1)) K) {i j : Fin 2} (h : i ≠ j)
    (zero : matrixDerivation (binaryCoefficientLieMatrix n (Matrix.single i j 1)) q = 0)
    (p : BinaryForm K n) (t : K) :
    aeval (binaryCoefficients n (binaryRepresentation n (SpecialLinearGroup.transvection h t) p)) q =
      aeval (binaryCoefficients n p) q := by
  let Q := polynomialTransvectionPath q p i j
  have derivative : Q.derivative = 0 := by
    apply Polynomial.zero_of_eval_zero
    intro s
    rw [← Polynomial.taylor_coeff_one, polynomialTransvectionPath_translate q p h,
      polynomialTransvectionPath_first, zero, map_zero]
  have constant (s : K) : Q.eval s = Q.eval 0 := by
    rw [Polynomial.eq_C_of_derivative_eq_zero derivative, Polynomial.eval_C, Polynomial.eval_C]
  have evalConst := constant (-t)
  change (polynomialTransvectionPath q p i j).eval (-t) = (polynomialTransvectionPath q p i j).eval 0 at evalConst
  rw [polynomialTransvectionPath_eval q p h, polynomialTransvectionPath_eval q p h,
    transvection_inv, neg_neg, transvection_coeff_zero, inv_one, map_one, Module.End.one_apply] at evalConst
  exact evalConst

/-- The unipotent generators detect invariance for the full determinant-one group. -/
theorem isBinaryInvariant_of_matrixDerivation_zero [CharZero K]
    (q : MvPolynomial (Fin (n + 1)) K)
    (zero : ∀ i j : Fin 2, i ≠ j →
      matrixDerivation (binaryCoefficientLieMatrix n (Matrix.single i j 1)) q = 0) :
    IsBinaryInvariant q := by
  let P (g : Matrix.SpecialLinearGroup (Fin 2) K) := ∀ p : BinaryForm K n,
    aeval (binaryCoefficients n (binaryRepresentation n g p)) q = aeval (binaryCoefficients n p) q
  intro g
  change P g
  apply Matrix.SL2.transvection_induction P
  · intro i j different t p
    exact eval_transvection_eq_of_matrixDerivation_zero q different (zero i j different) p t
  · intro a b ha hb p
    rw [map_mul, Module.End.mul_apply, ha (binaryRepresentation n b p), hb p]

end Undec.SingleConstraint
