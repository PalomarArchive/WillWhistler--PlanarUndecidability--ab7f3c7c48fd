module

public import Undec.Core.Holant.Core.FinitePowerSums
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Explicit Lagrange coefficients for finite power-moment recovery

The transpose-Vandermonde inverse used by the CSP reduction has an
explicit polynomial formula. For each candidate node, its row consists
of the coefficients of that node's Lagrange basis polynomial. This
identity fixes the exact target for a future costed polynomial-arithmetic
machine without relying on a matrix inverse as its implementation.
-/

@[expose] public section

namespace Undec.Core.Holant

open scoped Classical BigOperators Matrix
open Polynomial

universe u

variable {K : Type u} [Field K] {n : ℕ}

/-- The coefficient matrix of the Lagrange basis polynomials for one
indexed finite node family. -/
noncomputable def lagrangeCoefficientMatrix
    (node : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i k =>
    (Lagrange.basis Finset.univ node i).coeff k.val

/-- A degree-`< n` Lagrange basis polynomial evaluates by summing its
first `n` coefficients. -/
theorem lagrangeBasis_eval_eq_coeffSum
    (node : Fin n → K) (hinjective : Function.Injective node)
    (i j : Fin n) :
    (Lagrange.basis Finset.univ node i).eval (node j) =
      ∑ k : Fin n,
        (Lagrange.basis Finset.univ node i).coeff k.val *
          node j ^ k.val := by
  have hdegree :
      (Lagrange.basis Finset.univ node i).natDegree < n := by
    rw [Lagrange.natDegree_basis
      (s := Finset.univ) (v := node) (i := i)
      (fun a _ b _ hab => hinjective hab)
      (Finset.mem_univ i)]
    simp only [Finset.card_univ, Fintype.card_fin]
    have hi := i.isLt
    omega
  rw [Polynomial.eval_eq_sum_range' hdegree]
  exact (Fin.sum_univ_eq_sum_range
    (fun k : ℕ =>
      (Lagrange.basis Finset.univ node i).coeff k *
        node j ^ k) n).symm

/-- The Lagrange coefficient matrix is a right inverse of the
transpose Vandermonde matrix on injective nodes. -/
theorem lagrangeCoefficientMatrix_mul_vandermondeTranspose
    (node : Fin n → K) (hinjective : Function.Injective node) :
    lagrangeCoefficientMatrix node * (Matrix.vandermonde node)ᵀ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.vandermonde_apply, Matrix.one_apply,
    lagrangeCoefficientMatrix, Matrix.of_apply]
  rw [← lagrangeBasis_eval_eq_coeffSum node hinjective i j]
  by_cases hij : i = j
  · subst j
    simp [Lagrange.eval_basis_self
      (fun a _ b _ hab => hinjective hab)
      (Finset.mem_univ i)]
  · simp [hij, Lagrange.eval_basis_of_ne
      hij (Finset.mem_univ j)]

/-- Every row of the transpose-Vandermonde inverse consists of the
corresponding Lagrange basis coefficients. -/
theorem lagrangeCoefficientMatrix_eq_vandermondeTranspose_inv
    (node : Fin n → K) (hinjective : Function.Injective node) :
    lagrangeCoefficientMatrix node =
      ((Matrix.vandermonde node)ᵀ)⁻¹ := by
  let V := (Matrix.vandermonde node)ᵀ
  have hdet : V.det ≠ 0 := by
    simpa only [V, Matrix.det_transpose] using
      (Matrix.det_vandermonde_ne_zero_iff.mpr hinjective)
  have hunit : IsUnit V.det := isUnit_iff_ne_zero.mpr hdet
  have hmul : lagrangeCoefficientMatrix node * V = 1 :=
    lagrangeCoefficientMatrix_mul_vandermondeTranspose
      node hinjective
  calc
    lagrangeCoefficientMatrix node =
        lagrangeCoefficientMatrix node * 1 := by simp
    _ = lagrangeCoefficientMatrix node * (V * V⁻¹) := by
      rw [Matrix.mul_nonsing_inv V hunit]
    _ = (lagrangeCoefficientMatrix node * V) * V⁻¹ := by
      rw [Matrix.mul_assoc]
    _ = V⁻¹ := by rw [hmul, Matrix.one_mul]

/-- The explicit Lagrange coefficient sum computes the same vector as
the inverse moment matrix, for arbitrary supplied moments. -/
theorem lagrangePowerRecovery_eq_vandermondeInverse
    (node : Fin n → K) (hinjective : Function.Injective node)
    (moments : Fin n → K) :
    (fun i : Fin n =>
      ∑ k : Fin n,
        (Lagrange.basis Finset.univ node i).coeff k.val *
          moments k) =
      ((Matrix.vandermonde node)ᵀ)⁻¹ *ᵥ moments := by
  rw [← lagrangeCoefficientMatrix_eq_vandermondeTranspose_inv
    node hinjective]
  funext i
  simp [Matrix.mulVec, dotProduct,
    lagrangeCoefficientMatrix]

end Undec.Core.Holant
