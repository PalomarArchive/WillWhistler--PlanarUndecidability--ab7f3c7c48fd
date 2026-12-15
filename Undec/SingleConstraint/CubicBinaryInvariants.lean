module

public import Undec.SingleConstraint.BinaryReynolds
public import Undec.SingleConstraint.BinaryOrbitSeparator
public import Undec.SingleConstraint.OrbitTranscendenceTransport
public import Undec.SingleConstraint.PauliInvariantCount
public import Undec.SingleConstraint.HomogeneousInvariants

/-! The cubic bound for invariants of even-degree binary forms. -/

@[expose] public section

namespace Undec.SingleConstraint

open MvPolynomial
open scoped Matrix

variable {K : Type} [Field K]

private theorem exists_cubic_binaryInvariant_of_dimension_count [CharZero K] [IsAlgClosed K]
    {j k factor : ℕ} (hj : 0 < j) (hk : 0 < k) (p : BinaryForm K (2 * j)) (nonzero : p.val ≠ 0)
    (roots : HasThreeDistinctLinearFactors p.val)
    (S : Subalgebra K (MvPolynomial (Fin 4) K))
    (det_mem : X 0 * X 3 - X 1 * X 2 ∈ S) (coeff_mem : ∀ i, genericOrbitCoefficient p i ∈ S)
    (dimension : ∀ N : ℕ,
      factor * Module.finrank K ↥(homogeneousSubmodule (Fin 4) K (2 * N) ⊓ S.toSubmodule) ≤
        (2 * N + 3).choose 3 + 3 * (N + 1))
    (q : MvPolynomial (Fin (2 * j + 1)) K) (qHom : q.IsHomogeneous k) (qInvariant : IsBinaryInvariant q)
    (nonvanishing : aeval (binaryCoefficients (2 * j) p) q ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ factor * m ≤ (2 * j)^3 ∧ ∃ t : MvPolynomial (Fin (2 * j + 1)) K,
      t.IsHomogeneous m ∧ IsBinaryInvariant t ∧ aeval (binaryCoefficients (2 * j) p) t ≠ 0 := by
  have generic_trdeg :=
    trdeg_genericOrbitCoefficients_of_three_roots (by omega : 0 < 2 * j) p nonzero roots
  have detOne_trdeg := trdeg_detOneOrbitCoefficients_of_three_roots p nonzero roots
  obtain ⟨s, degree, constant, vanish⟩ :=
    exists_polynomialOrbitSeparator hj hk p generic_trdeg detOne_trdeg S det_mem coeff_mem dimension
      q qHom qInvariant nonvanishing
  obtain ⟨r, rDegree, rSame, rInv, rZero⟩ := exists_invariantOrbitSeparator p s le_rfl vanish
  obtain ⟨m, mPos, mBound, t, tHom, tInv, tNe⟩ :=
    exists_nonvanishing_homogeneousComponent p r rDegree rInv rZero (rSame.trans_ne constant)
  exact ⟨m, mPos, (Nat.mul_le_mul_left factor mBound).trans degree, t, tHom, tInv, tNe⟩

/-- On an even-degree binary form with at least three distinct roots,
any nonvanishing homogeneous invariant can be replaced by one of positive
degree at most the cube of the form's degree. -/
theorem exists_cubic_binaryInvariant [CharZero K] [IsAlgClosed K] {j k : ℕ}
    (hj : 0 < j) (hk : 0 < k) (p : BinaryForm K (2 * j)) (nonzero : p.val ≠ 0)
    (roots : HasThreeDistinctLinearFactors p.val)
    (q : MvPolynomial (Fin (2 * j + 1)) K) (qHom : q.IsHomogeneous k) (qInvariant : IsBinaryInvariant q)
    (nonvanishing : aeval (binaryCoefficients (2 * j) p) q ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ m ≤ (2 * j)^3 ∧ ∃ t : MvPolynomial (Fin (2 * j + 1)) K,
      t.IsHomogeneous m ∧ IsBinaryInvariant t ∧ aeval (binaryCoefficients (2 * j) p) t ≠ 0 := by
  have dimension (N : ℕ) :
      1 * Module.finrank K ↥(homogeneousSubmodule (Fin 4) K (2 * N) ⊓
        (⊤ : Subalgebra K (MvPolynomial (Fin 4) K)).toSubmodule) ≤
        (2 * N + 3).choose 3 + 3 * (N + 1) := by
    let : FiniteDimensional K (homogeneousSubmodule (Fin 4) K (2 * N)) :=
      (Submodule.fg_iff_finiteDimensional _).mp (homogeneousSubmodule_fg (Fin 4) K _)
    rw [one_mul]
    exact (Submodule.finrank_mono inf_le_left).trans
      ((finrank_fourVariableHomogeneous_le K _).trans (Nat.le_add_right _ _))
  simpa only [one_mul] using
    exists_cubic_binaryInvariant_of_dimension_count hj hk p nonzero roots ⊤
      (by simp) (by simp) dimension q qHom qInvariant nonvanishing

/-- A form of degree `2*j` fixed by the two determinant-one Pauli
generators has the improved bound `2*j^3` on a nonvanishing invariant. -/
theorem exists_cubic_binaryInvariant_of_pauli_fixed [CharZero K] [IsAlgClosed K] {j k : ℕ}
    (hj : 0 < j) (hk : 0 < k) (p : BinaryForm K (2 * j)) (nonzero : p.val ≠ 0)
    (roots : HasThreeDistinctLinearFactors p.val)
    (ζ : K) (hζ : ζ ^ 2 = -1)
    (swap : binarySubstitute (2 * j) !![0, ζ; ζ, 0] p = p)
    (sign : binarySubstitute (2 * j) !![ζ, 0; 0, -ζ] p = p)
    (q : MvPolynomial (Fin (2 * j + 1)) K) (qHom : q.IsHomogeneous k) (qInvariant : IsBinaryInvariant q)
    (nonvanishing : aeval (binaryCoefficients (2 * j) p) q ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 2 * j^3 ∧ ∃ t : MvPolynomial (Fin (2 * j + 1)) K,
      t.IsHomogeneous m ∧ IsBinaryInvariant t ∧ aeval (binaryCoefficients (2 * j) p) t ≠ 0 := by
  let S := pauliInvariantAlgebra ζ
  have det_mem : X 0 * X 3 - X 1 * X 2 ∈ S := by
    apply (mem_pauliInvariantAlgebra ζ _).mpr
    constructor <;> rw [matrixEntrySubstitution_det] <;> simp [Matrix.det_fin_two_of, ← pow_two, hζ]
  have coeff_mem (i : Fin (2 * j + 1)) : genericOrbitCoefficient p i ∈ S := by
    exact (mem_pauliInvariantAlgebra ζ _).mpr ⟨by rw [matrixEntrySubstitution_genericOrbitCoefficient, swap],
      by rw [matrixEntrySubstitution_genericOrbitCoefficient, sign]⟩
  obtain ⟨m, mPos, mBound, t, tHom, tInv, tNe⟩ :=
    exists_cubic_binaryInvariant_of_dimension_count hj hk p nonzero roots S det_mem coeff_mem
      (four_mul_finrank_pauliInvariantSubmodule_le hζ) q qHom qInvariant nonvanishing
  rw [show (2 * j)^3 = 4 * (2 * j^3) by ring] at mBound
  exact ⟨m, mPos, by omega, t, tHom, tInv, tNe⟩

end Undec.SingleConstraint
