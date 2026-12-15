module

public import Undec.SingleConstraint.LinearDerivations

/-! Polynomial paths and their first-order coefficient. -/

@[expose] public section

namespace Undec.SingleConstraint

open MvPolynomial
open scoped BigOperators Matrix

variable {K : Type*} [Field K]

/-- Act on the coefficients of a polynomial by a linear map. -/
noncomputable def mapPolynomialCoefficients {A B : Type*} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₗ[K] B) : Polynomial A →ₗ[K] Polynomial B :=
  PolynomialModule.equivPolynomial.toLinearMap.comp
    ((PolynomialModule.map K f).comp PolynomialModule.equivPolynomial.symm.toLinearMap)

@[simp] theorem coeff_mapPolynomialCoefficients {A B : Type*} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₗ[K] B) (p : Polynomial A) (i : ℕ) :
    (mapPolynomialCoefficients f p).coeff i = f (p.coeff i) :=
  rfl

theorem aeval_mapPolynomialCoefficients {A B : Type*} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₗ[K] B) (p : Polynomial A) (t : K) :
    (mapPolynomialCoefficients f p).eval (algebraMap K B t) =
      f (p.eval (algebraMap K A t)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | monomial n a =>
      have reads : mapPolynomialCoefficients f (Polynomial.monomial n a) =
          Polynomial.monomial n (f a) := by
        ext i
        simp only [coeff_mapPolynomialCoefficients, Polynomial.coeff_monomial, apply_ite f, map_zero]
      rw [reads, Polynomial.eval_monomial, Polynomial.eval_monomial, mul_comm (f a), mul_comm a,
        ← map_pow, ← map_pow]
      rw [← Algebra.smul_def, ← Algebra.smul_def, map_smul]

section FirstOrder

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The path given by substitution by the affine matrix family 1 − tA. -/
noncomputable def matrixPath (A : Matrix σ σ K) : MvPolynomial σ K →ₐ[K] Polynomial (MvPolynomial σ K) :=
  aeval (fun i => Polynomial.C (X i) + Polynomial.X * Polynomial.C (matrixDerivation A (X i)))

@[simp] theorem matrixPath_X (A : Matrix σ σ K) (i : σ) :
    matrixPath A (X i) = Polynomial.C (X i) + Polynomial.X * Polynomial.C (matrixDerivation A (X i)) :=
  aeval_X _ _

theorem aeval_matrixPath (A : Matrix σ σ K) (p : MvPolynomial σ K) (t : K) :
    (matrixPath A p).eval (C t) =
      aeval (fun i => ∑ j, C (((1 : Matrix σ σ K) - t • A) i j) * X j) p := by
  have composed :
      ((Polynomial.aeval (C t : MvPolynomial σ K)).restrictScalars K).comp (matrixPath A) =
        aeval (fun i => ∑ j, C (((1 : Matrix σ σ K) - t • A) i j) * X j) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply, matrixPath_X, map_add, map_mul,
      Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C, aeval_X,
      Algebra.algebraMap_self_apply, Algebra.algebraMap_self_apply]
    rw [matrixDerivation_X]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub, sub_mul, Finset.sum_sub_distrib]
    have first : (∑ j, C ((1 : Matrix σ σ K) i j) * X j : MvPolynomial σ K) = X i := by
      simp only [Matrix.one_apply, apply_ite C, map_zero, map_one, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [first, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc, ← map_mul, mul_neg, map_neg, neg_mul]
  exact congrArg (fun f : MvPolynomial σ K →ₐ[K] MvPolynomial σ K => f p) composed

@[simp] theorem coeff_zero_matrixPath (A : Matrix σ σ K) (p : MvPolynomial σ K) :
    (matrixPath A p).coeff 0 = p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [algHom_C, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]
  | mul_X p i hp => simp [hp]

theorem coeff_one_matrixPath (A : Matrix σ σ K) (p : MvPolynomial σ K) :
    (matrixPath A p).coeff 1 = matrixDerivation A p := by
  induction p using MvPolynomial.induction_on with
  | C r =>
      simp only [algHom_C, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq,
        Polynomial.coeff_C, one_ne_zero, ite_false]
      exact ((matrixDerivation A).map_algebraMap r).symm
  | add p q hp hq =>
      simp only [map_add, Polynomial.coeff_add, hp, hq]
  | mul_X p i hp =>
      rw [map_mul, Polynomial.mul_coeff_one, coeff_zero_matrixPath, coeff_zero_matrixPath, hp,
        Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      have read : (matrixPath A (X i)).coeff 1 = matrixDerivation A (X i) := by
        simp [matrixPath_X, Polynomial.coeff_X_mul]
      rw [read, mul_comm (matrixDerivation A p)]

theorem aeval_matrixDerivation_X (A : Matrix σ σ K) (x : σ → K) (i : σ) :
    aeval x (matrixDerivation A (X i)) = -(A *ᵥ x) i := by
  rw [matrixDerivation_X, Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
  simp only [map_sum, map_mul, aeval_C, aeval_X, Algebra.algebraMap_self_apply, neg_mul]

/-- The first coefficient of a polynomial evaluated along a path only
uses the base point and the first coefficients of the path coordinates. -/
theorem coeff_one_aeval_of_matrixDerivation (A : Matrix σ σ K) (x : σ → K)
    (path : σ → Polynomial K) (base : ∀ i, (path i).coeff 0 = x i)
    (direction : ∀ i, (path i).coeff 1 = -(A *ᵥ x) i) (p : MvPolynomial σ K) :
    (aeval path p).coeff 1 = aeval x (matrixDerivation A p) := by
  have base_of (p : MvPolynomial σ K) : (aeval path p).coeff 0 = aeval x p := by
    have read : (Polynomial.aeval (0 : K)).comp (aeval path) = aeval x := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, aeval_X, aeval_X]
      exact (Polynomial.coeff_zero_eq_aeval_zero _).symm.trans (base i)
    have eq := congrArg (fun f : MvPolynomial σ K →ₐ[K] K => f p) read
    rwa [Polynomial.coeff_zero_eq_aeval_zero]
  induction p using MvPolynomial.induction_on with
  | C r =>
      have zero : matrixDerivation A (C r) = 0 := (matrixDerivation A).map_algebraMap r
      simp [zero]
  | add p q hp hq =>
      simp only [map_add, Polynomial.coeff_add, hp, hq]
  | mul_X p i hp =>
      rw [map_mul, Polynomial.mul_coeff_one, base_of, base_of, hp,
        Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      simp only [aeval_X, direction, map_add, map_mul, aeval_matrixDerivation_X]
      rw [mul_comm (aeval x (matrixDerivation A p))]

end FirstOrder

end Undec.SingleConstraint
