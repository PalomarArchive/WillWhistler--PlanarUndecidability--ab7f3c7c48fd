module

public import Undec.SingleConstraint.BinaryCoordinates

/-! Differentiation of inverse linear substitutions. -/

@[expose] public section

namespace Undec.SingleConstraint

open MvPolynomial
open scoped BigOperators Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

section MatrixDerivation

variable {K σ : Type*} [Field K] [Fintype σ] [DecidableEq σ]

private noncomputable def matrixVectorField (A : Matrix σ σ K) (i : σ) : MvPolynomial σ K :=
  ∑ j, C (-A i j) * X j

omit [DecidableEq σ] in
private theorem matrixVectorField_homogeneous (A : Matrix σ σ K) (i : σ) :
    (matrixVectorField A i).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ (fun j _ => (isHomogeneous_X K j).C_mul _)

omit [DecidableEq σ] in
private theorem compose_matrixDerivation (A B : Matrix σ σ K) (i : σ) :
    mkDerivation K (matrixVectorField A) (matrixVectorField B i) =
      ∑ k, C ((B * A) i k) * X k := by
  let D := mkDerivation K (matrixVectorField A)
  have constant (r : K) : D (C r) = 0 := D.map_algebraMap r
  change D (matrixVectorField B i) = _
  simp only [matrixVectorField, map_sum, Derivation.leibniz, constant, smul_eq_mul, mul_zero, add_zero]
  have read (j : σ) : D (X j) = matrixVectorField A j := mkDerivation_X _ _ _
  simp only [read, matrixVectorField, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Matrix.mul_apply, map_sum, Finset.sum_mul, ← mul_assoc, ← map_mul, neg_mul_neg]

/-- The infinitesimal action of a matrix acting by inverse substitution
on polynomials in its coordinates. -/
@[no_expose] noncomputable def matrixDerivation :
    Matrix σ σ K →ₗ⁅K⁆ Derivation K (MvPolynomial σ K) (MvPolynomial σ K) where
  toFun A := mkDerivation K (matrixVectorField A)
  map_add' A B := by
    apply MvPolynomial.derivation_ext
    intro i
    simp only [mkDerivation_X, Derivation.add_apply, matrixVectorField, Matrix.add_apply,
      neg_add, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' t A := by
    apply MvPolynomial.derivation_ext
    intro i
    simp only [mkDerivation_X, Derivation.smul_apply, matrixVectorField, Matrix.smul_apply,
      RingHom.id_apply]
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_eq_mul, ← mul_neg, map_mul, mul_assoc]
  map_lie' {A B} := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [mkDerivation_X]
    change matrixVectorField ⁅A, B⁆ i =
      ⁅mkDerivation K (matrixVectorField A), mkDerivation K (matrixVectorField B)⁆ (X i)
    rw [Derivation.commutator_apply, mkDerivation_X, mkDerivation_X,
      compose_matrixDerivation, compose_matrixDerivation]
    simp only [matrixVectorField, Ring.lie_def, Matrix.sub_apply, neg_sub, map_sub, sub_mul, Finset.sum_sub_distrib]

@[simp] theorem matrixDerivation_X (A : Matrix σ σ K) (i : σ) :
    matrixDerivation A (X i) = ∑ j, C (-A i j) * X j :=
  mkDerivation_X K (matrixVectorField A) i

private theorem mkDerivation_eq_sum_pderiv (f : σ → MvPolynomial σ K) :
    mkDerivation K f = ∑ i, f i • pderiv i := by
  apply MvPolynomial.derivation_ext
  intro j
  rw [mkDerivation_X]
  change f j = (∑ i, f i • pderiv i : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)).toLinearMap (X j)
  simp only [Derivation.coe_sum_linearMap, Derivation.coeFn_coe, LinearMap.sum_apply,
    Derivation.smul_apply, pderiv_X,
    Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- Matrix derivations preserve each homogeneous subspace. -/
theorem matrixDerivation_isHomogeneous (A : Matrix σ σ K) {p : MvPolynomial σ K} {n : ℕ}
    (h : p.IsHomogeneous n) : (matrixDerivation A p).IsHomogeneous n := by
  cases n with
  | zero =>
      rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h
      have zero (r : K) : matrixDerivation A (C r) = 0 := (matrixDerivation A).map_algebraMap r
      rw [h, zero]
      exact isHomogeneous_zero _ _ _
  | succ n =>
      change (mkDerivation K (matrixVectorField A) p).IsHomogeneous (n + 1)
      rw [mkDerivation_eq_sum_pderiv]
      change ((∑ i, matrixVectorField A i • pderiv i :
        Derivation K (MvPolynomial σ K) (MvPolynomial σ K)).toLinearMap p).IsHomogeneous (n + 1)
      simp only [Derivation.coe_sum_linearMap, Derivation.coeFn_coe, LinearMap.sum_apply,
        Derivation.smul_apply, smul_eq_mul]
      apply IsHomogeneous.sum
      intro i _
      simpa only [Nat.succ_sub_one, Nat.add_comm] using
        (matrixVectorField_homogeneous A i).mul (h.pderiv (i := i))

/-- Matrix derivations preserve the total degree filtration. -/
theorem matrixDerivation_totalDegree_le (A : Matrix σ σ K) (p : MvPolynomial σ K) :
    (matrixDerivation A p).totalDegree ≤ p.totalDegree := by
  have expanded : matrixDerivation A p =
      ∑ e ∈ p.support, matrixDerivation A (monomial e (p.coeff e)) := by
    rw [← map_sum, ← p.as_sum]
  rw [expanded]
  apply totalDegree_finsetSum_le
  intro e he
  have degree := (matrixDerivation_isHomogeneous A (isHomogeneous_monomial (p.coeff e)
    (n := e.degree) rfl)).totalDegree_le
  rw [Finsupp.degree_apply] at degree
  exact degree.trans (le_totalDegree he)

end MatrixDerivation

/-- Restrict the action of a Lie algebra by derivations to a stable subspace. -/
noncomputable def derivationOn {K L A : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [CommRing A] [Algebra K A] (D : L →ₗ⁅K⁆ Derivation K A A) (V : Submodule K A)
    (stable : ∀ (a : L) (p : A), p ∈ V → D a p ∈ V) :
    L →ₗ⁅K⁆ Module.End K V where
  toFun a := (D a).toLinearMap.restrict (stable a)
  map_add' A B := by
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    change D (A + B) p.val = D A p.val + D B p.val
    rw [map_add, Derivation.add_apply]
  map_smul' t A := by
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    change D (t • A) p.val = t • D A p.val
    rw [map_smul, Derivation.smul_apply]
  map_lie' {A B} := by
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    change D ⁅A, B⁆ p.val = D A (D B p.val) - D B (D A p.val)
    rw [LieHom.map_lie, Derivation.commutator_apply]

@[simp] theorem derivationOn_apply {K L A : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [CommRing A] [Algebra K A] (D : L →ₗ⁅K⁆ Derivation K A A) (V : Submodule K A)
    (stable : ∀ (a : L) (p : A), p ∈ V → D a p ∈ V) (a : L) (p : V) :
    (derivationOn D V stable a p).val = D a p.val :=
  rfl

variable {K : Type*} [Field K]

/-- The infinitesimal action on the binary forms of degree n. -/
noncomputable def binaryLieRepresentation (n : ℕ) :
    Matrix (Fin 2) (Fin 2) K →ₗ⁅K⁆ Module.End K (BinaryForm K n) :=
  derivationOn matrixDerivation _ (fun A _ h => matrixDerivation_isHomogeneous A h)

/-- The infinitesimal action on the vector of binary coefficients. -/
noncomputable def binaryCoefficientLieMatrix (n : ℕ) :
    Matrix (Fin 2) (Fin 2) K →ₗ⁅K⁆ Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  (lieEquivMatrix'.toLieHom.comp (binaryCoefficients (K := K) n).lieConj.toLieHom).comp
    (binaryLieRepresentation n)

theorem binaryCoefficientLieMatrix_mulVec (n : ℕ) (A : Matrix (Fin 2) (Fin 2) K)
    (p : BinaryForm K n) :
    (binaryCoefficientLieMatrix n A) *ᵥ (binaryCoefficients n p) =
      binaryCoefficients n (binaryLieRepresentation n A p) := by
  change LinearMap.toMatrix'
      ((binaryCoefficients (K := K) n).conj (binaryLieRepresentation n A)) *ᵥ (binaryCoefficients n p) = _
  rw [LinearMap.toMatrix'_mulVec, LinearEquiv.conj_apply]
  simp

end Undec.SingleConstraint
