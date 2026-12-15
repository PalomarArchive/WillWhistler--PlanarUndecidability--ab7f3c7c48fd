module

public import Undec.Statement.Defs

/-! Binary forms and the left action by inverse special-linear substitution. -/

@[expose] public section

namespace Undec.SingleConstraint

open MvPolynomial
open scoped BigOperators

variable (K : Type*) [CommRing K]

/-- A binary form is a homogeneous polynomial in two variables. -/
abbrev BinaryForm (n : ℕ) := MvPolynomial.homogeneousSubmodule (Fin 2) K n

/-- Substitution of a pair of linear forms defined by a two-by-two matrix. -/
noncomputable def binarySubstitution (g : Matrix (Fin 2) (Fin 2) K) :
    MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval (fun i => ∑ j, C (g i j) * X j)

variable {K}

@[simp] theorem binarySubstitution_X (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) :
    binarySubstitution K g (X i) = ∑ j, C (g i j) * X j :=
  aeval_X _ _

@[simp] theorem binarySubstitution_one :
    binarySubstitution K (1 : Matrix (Fin 2) (Fin 2) K) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [binarySubstitution_X, AlgHom.id_apply, Matrix.one_apply, apply_ite C,
    map_one, map_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Substituting successively multiplies the matrices in the reverse order. -/
theorem binarySubstitution_comp (g h : Matrix (Fin 2) (Fin 2) K) :
    (binarySubstitution K g).comp (binarySubstitution K h) = binarySubstitution K (h * g) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, binarySubstitution_X, map_mul, algHom_C,
    Matrix.mul_apply, Fin.sum_univ_two, map_add, MvPolynomial.algebraMap_eq]
  ring

private theorem linearCoordinate_homogeneous (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) :
    (∑ j, C (g i j) * X j : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
  apply MvPolynomial.IsHomogeneous.sum
  exact fun j _ => (MvPolynomial.isHomogeneous_X K j).C_mul _

/-- Matrix substitution on the submodule of binary forms of one degree. -/
noncomputable def binarySubstitute (n : ℕ) (g : Matrix (Fin 2) (Fin 2) K) :
    BinaryForm K n →ₗ[K] BinaryForm K n where
  toFun p := ⟨binarySubstitution K g p.val, by
    have h : p.val.IsHomogeneous n := p.property
    change (binarySubstitution K g p.val).IsHomogeneous n
    simpa only [binarySubstitution, one_mul] using h.aeval _ (linearCoordinate_homogeneous g)⟩
  map_add' p q := Subtype.ext (map_add (binarySubstitution K g) p.val q.val)
  map_smul' c p := Subtype.ext (map_smul (binarySubstitution K g) c p.val)

@[simp] theorem binarySubstitute_apply_val (n : ℕ) (g : Matrix (Fin 2) (Fin 2) K) (p : BinaryForm K n) :
    (binarySubstitute n g p).val = binarySubstitution K g p.val := rfl

@[simp] theorem binarySubstitute_one (n : ℕ) :
    binarySubstitute n (1 : Matrix (Fin 2) (Fin 2) K) = 1 := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  exact congrArg (fun f : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K => f p.val)
    binarySubstitution_one

theorem binarySubstitute_mul (n : ℕ) (g h : Matrix (Fin 2) (Fin 2) K) :
    binarySubstitute n g * binarySubstitute n h = binarySubstitute n (h * g) := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  exact congrArg (fun f : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K => f p.val)
    (binarySubstitution_comp g h)

set_option maxHeartbeats 500000 in
/-- The determinant-one group acts from the left by substituting the inverse matrix. -/
noncomputable def binaryRepresentation (n : ℕ) :
    Matrix.SpecialLinearGroup (Fin 2) K →* Module.End K (BinaryForm K n) where
  toFun g := binarySubstitute n (g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) K).val
  map_one' := by
    change binarySubstitute n ((1 : Matrix.SpecialLinearGroup (Fin 2) K)⁻¹).val = 1
    rw [inv_one]
    exact binarySubstitute_one n
  map_mul' g h := by
    change binarySubstitute n ((g * h)⁻¹).val =
      binarySubstitute n g⁻¹.val * binarySubstitute n h⁻¹.val
    rw [mul_inv_rev, binarySubstitute_mul]
    rfl

/-- Ordinary evaluation commutes with matrix substitution. -/
theorem eval_binarySubstitution (g : Matrix (Fin 2) (Fin 2) K) (p : MvPolynomial (Fin 2) K)
    (x : Fin 2 → K) :
    eval x (binarySubstitution K g p) = eval (g.mulVec x) p := by
  have comp : (aeval (R := K) x).comp (binarySubstitution K g) = aeval (g.mulVec x) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [binarySubstitution_X]
  exact congrArg (fun f : MvPolynomial (Fin 2) K →ₐ[K] K => f p) comp

/-- A linear form in two variables described by its row of coefficients. -/
noncomputable def binaryLinearForm {K : Type} [Field K] (v : Fin 2 → K) : MvPolynomial (Fin 2) K :=
  C (v 0) * X 0 + C (v 1) * X 1

/-- The determinant detecting whether two nonzero linear forms have the same root. -/
def binaryRootDet {K : Type} [Field K] (u v : Fin 2 → K) : K :=
  u 0 * v 1 - u 1 * v 0

/-- Three factors with pairwise distinct projective roots divide the form. -/
def HasThreeDistinctLinearFactors {K : Type} [Field K] (p : MvPolynomial (Fin 2) K) : Prop :=
  ∃ u v w : Fin 2 → K,
    binaryRootDet u v ≠ 0 ∧ binaryRootDet w v ≠ 0 ∧ binaryRootDet u w ≠ 0 ∧
      binaryLinearForm u * binaryLinearForm v * binaryLinearForm w ∣ p

open scoped Matrix in
theorem binarySubstitution_binaryLinearForm {K : Type} [Field K] (g : Matrix (Fin 2) (Fin 2) K)
    (v : Fin 2 → K) :
    binarySubstitution K g (binaryLinearForm v) = binaryLinearForm (v ᵥ* g) := by
  simp only [binaryLinearForm, map_add, map_mul, algHom_C, MvPolynomial.algebraMap_eq, binarySubstitution_X,
    Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  ring

end Undec.SingleConstraint
