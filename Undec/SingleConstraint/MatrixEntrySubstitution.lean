module

public import Undec.SingleConstraint.OrbitTranscendence

/-! Left multiplication on the polynomial ring in four matrix entries. -/

@[expose] public section

namespace Undec.SingleConstraint

open MvPolynomial
open scoped Matrix

/-- The entries of a two-by-two matrix in row-major order. -/
def matrixEntries {R : Type*} (h : Matrix (Fin 2) (Fin 2) R) : Fin 4 → R :=
  ![h 0 0, h 0 1, h 1 0, h 1 1]

/-- The two-by-two matrix whose entries are listed in row-major order. -/
def matrixOfEntries {R : Type*} (x : Fin 4 → R) : Matrix (Fin 2) (Fin 2) R :=
  !![x 0, x 1; x 2, x 3]

@[simp] theorem matrixEntries_matrixOfEntries {R : Type*} (x : Fin 4 → R) :
    matrixEntries (matrixOfEntries x) = x := by
  funext i
  fin_cases i <;> rfl

private theorem matrixEntries_map {R S : Type*} (h : Matrix (Fin 2) (Fin 2) R) (f : R → S)
    (i : Fin 4) : matrixEntries (h.map f) i = f (matrixEntries h i) := by
  fin_cases i <;> rfl

variable {K : Type*} [CommRing K]

/-- Pullback along left multiplication of the generic matrix by `g`. -/
noncomputable def matrixEntrySubstitution (g : Matrix (Fin 2) (Fin 2) K) :
    MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 4) K :=
  aeval (matrixEntries (g.map (C : K →+* MvPolynomial (Fin 4) K) * matrixOfEntries X))

theorem matrixEntrySubstitution_X (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 4) :
    matrixEntrySubstitution g (X i) =
      ![C (g 0 0) * X 0 + C (g 0 1) * X 2,
        C (g 0 0) * X 1 + C (g 0 1) * X 3,
        C (g 1 0) * X 0 + C (g 1 1) * X 2,
        C (g 1 0) * X 1 + C (g 1 1) * X 3] i := by
  rw [matrixEntrySubstitution, aeval_X]
  fin_cases i <;> simp only [matrixEntries, Matrix.mul_apply, Fin.sum_univ_two] <;> rfl

/-- Evaluating a pullback evaluates the original polynomial at the product matrix. -/
theorem aeval_comp_matrixEntrySubstitution {S : Type*} [CommRing S] [Algebra K S]
    (g : Matrix (Fin 2) (Fin 2) K) (h : Matrix (Fin 2) (Fin 2) S) :
    (aeval (matrixEntries h)).comp (matrixEntrySubstitution g) =
      aeval (matrixEntries (g.map (algebraMap K S) * h)) := by
  have specializes : (matrixOfEntries (X : Fin 4 → MvPolynomial (Fin 4) K)).map
      (aeval (R := K) (matrixEntries h)) = h := by
    ext i j
    fin_cases i <;> fin_cases j <;> exact aeval_X _ _
  have constants : (g.map (C : K →+* MvPolynomial (Fin 4) K)).map
      (aeval (R := K) (matrixEntries h)) = g.map (algebraMap K S) := by
    ext i j
    exact aeval_C _ _
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, matrixEntrySubstitution, aeval_X]
  rw [← matrixEntries_map (g.map C * matrixOfEntries X) (aeval (matrixEntries h)) i,
    Matrix.map_mul, specializes, constants]

theorem aeval_matrixEntrySubstitution (g h : Matrix (Fin 2) (Fin 2) K)
    (p : MvPolynomial (Fin 4) K) :
    aeval (matrixEntries h) (matrixEntrySubstitution g p) = aeval (matrixEntries (g * h)) p := by
  have mapped : g.map (algebraMap K K) = g := Matrix.map_id g
  simpa only [AlgHom.comp_apply, mapped] using
    DFunLike.congr_fun (aeval_comp_matrixEntrySubstitution g h) p

@[simp] theorem matrixEntrySubstitution_one :
    matrixEntrySubstitution (1 : Matrix (Fin 2) (Fin 2) K) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [matrixEntrySubstitution, aeval_X, Matrix.map_one _ (map_zero C) (map_one C), one_mul,
    matrixEntries_matrixOfEntries, AlgHom.id_apply]

/-- Composition of the pullbacks reverses the order of the matrices. -/
theorem matrixEntrySubstitution_comp (g h : Matrix (Fin 2) (Fin 2) K) :
    (matrixEntrySubstitution g).comp (matrixEntrySubstitution h) =
      matrixEntrySubstitution (h * g) := by
  let m := g.map (C : K →+* MvPolynomial (Fin 4) K) * matrixOfEntries X
  change (aeval (matrixEntries m)).comp (matrixEntrySubstitution h) = _
  rw [aeval_comp_matrixEntrySubstitution, MvPolynomial.algebraMap_eq]
  simp only [m, matrixEntrySubstitution, Matrix.map_mul, mul_assoc]

/-- Pullback scales the determinant polynomial by the determinant of `g`. -/
theorem matrixEntrySubstitution_det (g : Matrix (Fin 2) (Fin 2) K) :
    matrixEntrySubstitution g (X 0 * X 3 - X 1 * X 2) =
      C g.det * (X 0 * X 3 - X 1 * X 2) := by
  let m : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 4) K) := matrixOfEntries X
  have determinant : m.det = X 0 * X 3 - X 1 * X 2 := Matrix.det_fin_two_of _ _ _ _
  rw [← determinant, AlgHom.map_det]
  have entries : m.map (matrixEntrySubstitution g) = g.map C * m := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> exact aeval_X _ _
  change (m.map (matrixEntrySubstitution g)).det = _
  rw [entries, Matrix.det_mul]
  exact congrArg (· * m.det) ((C : K →+* MvPolynomial (Fin 4) K).map_det g).symm

private theorem genericAffineOrbit_binarySubstitution (g : Matrix (Fin 2) (Fin 2) K)
    (p : MvPolynomial (Fin 2) K) :
    (genericAffineOrbit p).map (matrixEntrySubstitution g).toRingHom =
      genericAffineOrbit (binarySubstitution K g p) := by
  unfold genericAffineOrbit
  rw [map_affineMatrixSubstitution]
  have eq :
      affineMatrixSubstitution (matrixEntrySubstitution g (X 0)) (matrixEntrySubstitution g (X 1))
          (matrixEntrySubstitution g (X 2)) (matrixEntrySubstitution g (X 3)) =
        (affineMatrixSubstitution (X 0) (X 1) (X 2) (X 3)).comp (binarySubstitution K g) := by
    apply MvPolynomial.algHom_ext
    intro i
    rcases show i = 0 ∨ i = 1 by omega with rfl | rfl <;>
      simp only [AlgHom.comp_apply, affineMatrixSubstitution_X_zero,
        affineMatrixSubstitution_X_one, binarySubstitution_X, Fin.sum_univ_two, map_add,
        map_mul, algHom_C, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq,
        matrixEntrySubstitution_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
        Function.comp_apply, Matrix.cons_val_succ] <;> ring
  exact DFunLike.congr_fun eq p

/-- Changing the input form pulls back its coefficient functions by left multiplication. -/
theorem matrixEntrySubstitution_genericOrbitCoefficient {K : Type} [Field K] {n : ℕ}
    (g : Matrix (Fin 2) (Fin 2) K) (p : BinaryForm K n) (i : Fin (n + 1)) :
    matrixEntrySubstitution g (genericOrbitCoefficient p i) =
      genericOrbitCoefficient (binarySubstitute n g p) i := by
  unfold genericOrbitCoefficient
  rw [binarySubstitute_apply_val, ← genericAffineOrbit_binarySubstitution, Polynomial.coeff_map]
  rfl

end Undec.SingleConstraint
