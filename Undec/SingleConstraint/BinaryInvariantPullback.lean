module

public import Undec.SingleConstraint.BinaryCoordinates
public import Undec.SingleConstraint.ConjugationNormalization
public import Undec.SingleConstraint.TraceInvariantsRestitution

/-! Pullback of special-linear binary invariants to simultaneous matrix conjugation. -/

@[expose] public section

namespace Undec.SingleConstraint

open MvPolynomial TraceInvariants
open scoped BigOperators Matrix

variable {K : Type} [Field K] {ι M : Type*} [Fintype ι] [AddCommMonoid M] [Module K M]

/-- The linear map on coefficients expressed by a polynomial substitution in basis coordinates. -/
noncomputable def binaryInvariantPullback {m : ℕ} (basis : Module.Basis ι K M) (f : M →ₗ[K] BinaryForm K m) :
    MvPolynomial (Fin (m + 1)) K →ₐ[K] MvPolynomial ι K :=
  aeval (fun i => ∑ j, C (binaryCoefficients m (f (basis j)) i) * X j)

theorem binaryInvariantPullback_homogeneous {m d : ℕ} (basis : Module.Basis ι K M)
    (f : M →ₗ[K] BinaryForm K m) {q : MvPolynomial (Fin (m + 1)) K} (hq : q.IsHomogeneous d) :
    (binaryInvariantPullback basis f q).IsHomogeneous d := by
  unfold binaryInvariantPullback
  simpa only [one_mul] using hq.aeval (n := 1) _ (fun _ =>
    IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X _ _))

@[simp] theorem eval_binaryInvariantPullback {m : ℕ} (basis : Module.Basis ι K M)
    (f : M →ₗ[K] BinaryForm K m) (q : MvPolynomial (Fin (m + 1)) K) (Y : M) :
    eval (basis.repr Y) (binaryInvariantPullback basis f q) = aeval (binaryCoefficients m (f Y)) q := by
  have heq : (aeval (R := K) (basis.repr Y)).comp (binaryInvariantPullback basis f) =
      aeval (binaryCoefficients m (f Y)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, binaryInvariantPullback, aeval_X, map_sum, map_mul, aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply]
    symm
    calc
      _ = binaryCoefficients m (f (∑ j, basis.repr Y j • basis j)) i :=
        congrArg (fun Z => binaryCoefficients m (f Z) i) (basis.sum_repr Y).symm
      _ = _ := by simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  exact congrArg (fun g : MvPolynomial (Fin (m + 1)) K →ₐ[K] K => g q) heq

/-- An invariant binary coefficient polynomial pulls back to an invariant under all invertible matrices. -/
theorem binaryInvariantPullback_invariant [IsAlgClosed K] {m n : ℕ}
    (basis : Module.Basis ι K (MatrixTensor K 2 n)) (f : MatrixTensor K 2 n →ₗ[K] BinaryForm K m)
    (equiv : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) K) Y,
      f (conjugateTensor K n (Matrix.SpecialLinearGroup.toGL g) Y) = binaryRepresentation m g (f Y))
    (q : MvPolynomial (Fin (m + 1)) K) (invariant : IsBinaryInvariant q)
    (g : GL (Fin 2) K) (Y : MatrixTensor K 2 n) :
    eval (basis.repr (conjugateTensor K n g Y)) (binaryInvariantPullback basis f q) =
      eval (basis.repr Y) (binaryInvariantPullback basis f q) := by
  obtain ⟨s, hs⟩ := exists_sl_conjugateTensor n g
  rw [← hs, eval_binaryInvariantPullback, eval_binaryInvariantPullback, equiv]
  exact invariant s (f Y)

/-- A nonvanishing binary invariant gives a nonvanishing grouped trace in the same degree. -/
theorem exists_groupedTrace_of_binaryInvariant [CharZero K] [IsAlgClosed K] {m n d : ℕ}
    (basis : Module.Basis ι K (MatrixTensor K 2 n)) (f : MatrixTensor K 2 n →ₗ[K] BinaryForm K m)
    (equiv : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) K) Y,
      f (conjugateTensor K n (Matrix.SpecialLinearGroup.toGL g) Y) = binaryRepresentation m g (f Y))
    (q : MvPolynomial (Fin (m + 1)) K) (homogeneous : q.IsHomogeneous d) (invariant : IsBinaryInvariant q)
    (Y : MatrixTensor K 2 n) (hne : aeval (binaryCoefficients m (f Y)) q ≠ 0) :
    ∃ σ : Equiv.Perm (Fin (d * n)), groupedTrace (n := 2) K σ (fun _ => Y) ≠ 0 := by
  apply exists_groupedTrace_ne_zero K basis (binaryInvariantPullback basis f q)
    (binaryInvariantPullback_homogeneous basis f homogeneous)
    (binaryInvariantPullback_invariant basis f equiv q invariant) Y
  rwa [eval_binaryInvariantPullback]

@[simp] theorem binaryRepresentation_degreeZero (g : Matrix.SpecialLinearGroup (Fin 2) K) (p : BinaryForm K 0) :
    binaryRepresentation 0 g p = p := by
  have d : p.val.totalDegree = 0 := (totalDegree_zero_iff_isHomogeneous (Fin 2)).mpr p.property
  have h := totalDegree_eq_zero_iff_eq_C.mp d
  apply Subtype.ext
  change binarySubstitution K g⁻¹.val p.val = p.val
  rw [h, algHom_C, MvPolynomial.algebraMap_eq]

/-- On constant binary forms, the coordinate is a degree-one invariant. -/
theorem exists_binaryInvariant_degreeOne_of_constant (p : BinaryForm K 0) (hp : p ≠ 0) :
    ∃ q : MvPolynomial (Fin (0 + 1)) K, q.IsHomogeneous 1 ∧ IsBinaryInvariant q ∧
      aeval (binaryCoefficients 0 p) q ≠ 0 := by
  refine ⟨X 0, isHomogeneous_X K 0, fun g z => ?_, ?_⟩
  · rw [binaryRepresentation_degreeZero]
  · rw [aeval_X]
    intro h
    apply hp
    apply (binaryCoefficients 0).injective
    funext i
    have hi : i = 0 := by apply Fin.ext; omega
    rw [hi, map_zero]
    exact h

end Undec.SingleConstraint
