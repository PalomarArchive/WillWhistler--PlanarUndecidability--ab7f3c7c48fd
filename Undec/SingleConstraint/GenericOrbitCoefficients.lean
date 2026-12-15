module

public import Undec.SingleConstraint.BinaryCoordinates

/-! The homogeneous orbit coefficients as polynomials in the matrix entries. -/

@[expose] public section

namespace Undec.SingleConstraint

open MvPolynomial
open scoped BigOperators

section Substitution

variable {K L : Type*} [CommRing K] [CommRing L] [Algebra K L]

/-- Substitution of the two linear factors of the affine matrix action. -/
noncomputable def affineMatrixSubstitution (a b c d : L) :
    MvPolynomial (Fin 2) K →ₐ[K] Polynomial L :=
  aeval ![Polynomial.C a * Polynomial.X + Polynomial.C b,
    Polynomial.C c * Polynomial.X + Polynomial.C d]

@[simp] theorem affineMatrixSubstitution_X_zero (a b c d : L) :
    affineMatrixSubstitution (K := K) a b c d (X 0) =
      Polynomial.C a * Polynomial.X + Polynomial.C b := by
  simp [affineMatrixSubstitution]

@[simp] theorem affineMatrixSubstitution_X_one (a b c d : L) :
    affineMatrixSubstitution (K := K) a b c d (X 1) =
      Polynomial.C c * Polynomial.X + Polynomial.C d := by
  simp [affineMatrixSubstitution]

/-- Substitution of any chosen matrix commutes with specializing the entries
of the generic matrix. -/
theorem map_affineMatrixSubstitution {M : Type*} [CommRing M] [Algebra K M]
    (π : L →ₐ[K] M) (a b c d : L) (p : MvPolynomial (Fin 2) K) :
    (affineMatrixSubstitution a b c d p).map π.toRingHom =
      affineMatrixSubstitution (π a) (π b) (π c) (π d) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [affineMatrixSubstitution, Polynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add, Polynomial.map_add, hp, hq, map_add]
  | mul_X p i hp =>
      rw [map_mul, Polynomial.map_mul, hp, map_mul]
      congr 1
      fin_cases i <;> simp

/-- Affine matrix substitution is binary substitution followed by setting
the second variable to one. -/
theorem affineMatrixSubstitution_eq_binaryAffine (a b c d : L) (p : MvPolynomial (Fin 2) K) :
    affineMatrixSubstitution a b c d p =
      binaryAffine L (binarySubstitution L !![a, b; c, d] (MvPolynomial.map (algebraMap K L) p)) := by
  let coefficients : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) L :=
    { MvPolynomial.map (algebraMap K L) with
      commutes' := fun r => by simp [MvPolynomial.algebraMap_eq] }
  have eq : affineMatrixSubstitution a b c d =
      (((binaryAffine L).comp (binarySubstitution L !![a, b; c, d])).restrictScalars K).comp coefficients := by
    apply MvPolynomial.algHom_ext
    intro i
    change affineMatrixSubstitution a b c d (X i : MvPolynomial (Fin 2) K) =
      binaryAffine L (binarySubstitution L !![a, b; c, d] (MvPolynomial.map (algebraMap K L) (X i)))
    rw [MvPolynomial.map_X, binarySubstitution_X, Fin.sum_univ_two]
    fin_cases i <;> simp
  exact congrArg (fun f : MvPolynomial (Fin 2) K →ₐ[K] Polynomial L => f p) eq

/-- Scaling all variables in a homogeneous polynomial scales its value
by the corresponding power. -/
theorem aeval_scale_homogeneous {σ : Type*} [Fintype σ] {p : MvPolynomial σ K} {n : ℕ}
    (hp : p.IsHomogeneous n) (x : σ → L) (a : L) :
    aeval (fun i => a * x i) p = a^n * aeval x p := by
  rw [p.as_sum, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have degree := hp.degree_eq_sum_deg_support he
  rw [← Finsupp.degree_apply, Finsupp.degree_eq_sum] at degree
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp)]
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, degree]
  ring

end Substitution

section Invertibility

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- An invertible matrix gives a nonzero affine equation of a nonzero form. -/
theorem affineMatrixSubstitution_ne_zero {a b c d : L} (det : a * d - b * c ≠ 0)
    {p : MvPolynomial (Fin 2) K} {n : ℕ} (hp : p.IsHomogeneous n) (hnz : p ≠ 0) :
    affineMatrixSubstitution a b c d p ≠ 0 := by
  let g : Matrix (Fin 2) (Fin 2) L := !![a, b; c, d]
  have unit : IsUnit g.det := isUnit_iff_ne_zero.mpr (by simpa [g, Matrix.det_fin_two_of] using det)
  let pL : BinaryForm L n := ⟨MvPolynomial.map (algebraMap K L) p, hp.map _⟩
  have injective : Function.Injective (binarySubstitute n g) := by
    intro u v same
    have eq := congrArg (binarySubstitute n g⁻¹) same
    change (binarySubstitute n g⁻¹ * binarySubstitute n g) u =
      (binarySubstitute n g⁻¹ * binarySubstitute n g) v at eq
    simpa [binarySubstitute_mul, Matrix.mul_nonsing_inv _ unit] using eq
  rw [affineMatrixSubstitution_eq_binaryAffine]
  change binaryAffine L (binarySubstitute n g pL).val ≠ 0
  intro zero
  have h : binarySubstitute n g pL = 0 :=
    binaryAffine_injective n (zero.trans (map_zero (binaryAffine L)).symm)
  have pLzero : pL = 0 := injective (h.trans (map_zero _).symm)
  exact hnz (MvPolynomial.map_injective _ (algebraMap K L).injective
    (congrArg Subtype.val pLzero |>.trans (map_zero _).symm))

end Invertibility

section HomogeneousCoefficients

variable {K : Type*} [CommRing K]

private abbrev MatrixRing := MvPolynomial (Fin 4) K

private def CoefficientsHomogeneous (p : Polynomial (MatrixRing (K := K))) (degree : ℕ) : Prop :=
  ∀ i, (p.coeff i).IsHomogeneous degree

private theorem coefficientsHomogeneous_mul {p q : Polynomial (MatrixRing (K := K))}
    {m n : ℕ} (hp : CoefficientsHomogeneous p m) (hq : CoefficientsHomogeneous q n) :
    CoefficientsHomogeneous (p * q) (m + n) := by
  intro i
  rw [Polynomial.coeff_mul]
  apply IsHomogeneous.sum
  exact fun x _ => (hp x.1).mul (hq x.2)

private theorem coefficientsHomogeneous_pow {p : Polynomial (MatrixRing (K := K))}
    {degree : ℕ} (h : CoefficientsHomogeneous p degree) (n : ℕ) :
    CoefficientsHomogeneous (p^n) (n * degree) := by
  induction n with
  | zero =>
      intro i
      rw [pow_zero, Nat.zero_mul, Polynomial.coeff_one]
      split_ifs
      · exact isHomogeneous_one _ _
      · exact isHomogeneous_zero _ _ _
  | succ n ih =>
      rw [pow_succ, Nat.succ_mul]
      exact coefficientsHomogeneous_mul ih h

private theorem genericAffineLinear_homogeneous (i j : Fin 4) :
    CoefficientsHomogeneous (Polynomial.C (X i) * Polynomial.X + Polynomial.C (X j) :
      Polynomial (MatrixRing (K := K))) 1 := by
  intro a
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C, Polynomial.coeff_X]
  apply IsHomogeneous.add
  · split_ifs
    · simpa only [mul_one] using isHomogeneous_X K i
    · simpa only [mul_zero] using isHomogeneous_zero (Fin 4) K 1
  · split_ifs
    · exact isHomogeneous_X K j
    · exact isHomogeneous_zero _ _ _

/-- The generic affine orbit of a binary form, as a polynomial in the affine
variable with coefficients in the four matrix entries. -/
noncomputable def genericAffineOrbit (p : MvPolynomial (Fin 2) K) :
    Polynomial (MvPolynomial (Fin 4) K) :=
  affineMatrixSubstitution (X 0) (X 1) (X 2) (X 3) p

/-- Every orbit coefficient of a degree-n binary form is homogeneous of
degree n in the four matrix entries. -/
theorem genericAffineOrbit_coeff_homogeneous {p : MvPolynomial (Fin 2) K} {n : ℕ}
    (hp : p.IsHomogeneous n) (i : ℕ) : ((genericAffineOrbit p).coeff i).IsHomogeneous n := by
  unfold genericAffineOrbit
  rw [p.as_sum, map_sum, Polynomial.finsetSum_coeff]
  apply IsHomogeneous.sum
  intro e he
  have degree := hp.degree_eq_sum_deg_support he
  rw [← Finsupp.degree_apply, Finsupp.degree_eq_sum, Fin.sum_univ_two] at degree
  have hconstant : CoefficientsHomogeneous (Polynomial.C (C (p.coeff e)) : Polynomial (MatrixRing (K := K))) 0 := by
    intro j
    rw [Polynomial.coeff_C]
    split_ifs
    · exact isHomogeneous_C _ _
    · exact isHomogeneous_zero _ _ _
  have first := coefficientsHomogeneous_pow (genericAffineLinear_homogeneous (K := K) 0 1) (e 0)
  have second := coefficientsHomogeneous_pow (genericAffineLinear_homogeneous (K := K) 2 3) (e 1)
  have overall := coefficientsHomogeneous_mul hconstant (coefficientsHomogeneous_mul first second)
  rw [affineMatrixSubstitution, aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  rw [degree]
  simpa only [zero_add, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq] using overall i

/-- Specializing a generic coefficient gives the corresponding affine
coefficient after substitution by the specialized matrix. -/
theorem aeval_genericAffineOrbit_coeff {L : Type*} [CommRing L] [Algebra K L]
    (x : Fin 4 → L) (p : MvPolynomial (Fin 2) K) (i : ℕ) :
    aeval x ((genericAffineOrbit p).coeff i) =
      (affineMatrixSubstitution (x 0) (x 1) (x 2) (x 3) p).coeff i := by
  have h := congrArg (fun f : Polynomial L => f.coeff i)
    (map_affineMatrixSubstitution (aeval (R := K) x) (X 0) (X 1) (X 2) (X 3) p)
  simpa only [genericAffineOrbit, Polynomial.coeff_map, aeval_X, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom] using h

end HomogeneousCoefficients

end Undec.SingleConstraint
