module

public import Undec.SingleConstraint.PauliBinaryForm
public import Undec.SingleConstraint.BinaryInvariantPullback
public import Undec.SingleConstraint.BinaryRootCases
public import Undec.SingleConstraint.BinaryMatchingNonvanishing
public import Undec.SingleConstraint.CubicBinaryInvariants

/-! Bounded nonvanishing traces of Pauli-fixed tensors. -/

@[expose] public section

namespace Undec.SingleConstraint

open MvPolynomial TraceInvariants
open scoped BigOperators

/-- A nonzero Pauli-fixed tensor has a nonvanishing homogeneous
conjugation invariant of positive degree at most `2*n^3`. -/
theorem exists_pauli_homogeneousInvariant {n : ℕ} (hn : 0 < n) (Y : MatrixTensor Qbar 2 n) (hne : Y ≠ 0)
    (fixedSwap : conjugateTensor Qbar n (pauliUnit (1, 0)) Y = Y)
    (fixedSign : conjugateTensor Qbar n (pauliUnit (0, 1)) Y = Y) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 2 * n^3 ∧ ∃ p : MvPolynomial (FourTuple n) Qbar,
      p.IsHomogeneous d ∧
      (∀ (g : GL (Fin 2) Qbar) (X : MatrixTensor Qbar 2 n),
        eval ((pauliTensorBasis n).repr (conjugateTensor Qbar n g X)) p =
          eval ((pauliTensorBasis n).repr X) p) ∧ eval ((pauliTensorBasis n).repr Y) p ≠ 0 := by
  obtain ⟨ζ, hζ, j, hj, f, fnz, equiv, swap, sign, factors⟩ := exists_balanced_binaryForm Y hne fixedSwap fixedSign
  by_cases h₀ : j = 0
  · subst j
    obtain ⟨q, homogeneous, invariant, qne⟩ := exists_binaryInvariant_degreeOne_of_constant (f Y) fnz
    have bound : 1 ≤ n^3 := by simpa using Nat.pow_le_pow_left hn 3
    let b := pauliTensorBasis n
    exact ⟨1, Nat.one_pos, by omega, binaryInvariantPullback b f q,
      binaryInvariantPullback_homogeneous b f homogeneous,
      binaryInvariantPullback_invariant b f equiv q invariant,
      (eval_binaryInvariantPullback b f q Y).trans_ne qne⟩
  · have positive := Nat.pos_of_ne_zero h₀
    obtain ⟨rows, hrows, hprod, balanced⟩ := factors positive
    obtain ⟨d, hd, bound, q, homogeneous, invariant, qne⟩ :
        ∃ d : ℕ, 0 < d ∧ d ≤ 2 * j^3 ∧ ∃ q : MvPolynomial (Fin (2 * j + 1)) Qbar,
          q.IsHomogeneous d ∧ IsBinaryInvariant q ∧ aeval (binaryCoefficients (2 * j) (f Y)) q ≠ 0 := by
      rcases binaryFactors_three_or_two positive (f Y) rows hprod balanced with roots | ⟨i₀, i₁, _, covers⟩
      · obtain ⟨k, hk, q, homogeneous, invariant, qne⟩ :=
          exists_nonvanishing_binaryMatchingInvariant positive (f Y) rows hprod hrows balanced
        have formNe : (f Y).val ≠ 0 := fun h => fnz (Subtype.ext h)
        exact exists_cubic_binaryInvariant_of_pauli_fixed positive hk (f Y) formNe roots ζ hζ swap sign
          q homogeneous invariant qne
      · obtain ⟨q, homogeneous, invariant, qne⟩ :=
          exists_quadratic_binaryMatchingInvariant positive (f Y) rows hprod hrows balanced i₀ i₁ covers
        have bound : 1 ≤ j^3 := by simpa using Nat.pow_le_pow_left positive 3
        exact ⟨2, by decide, by omega, q, homogeneous, invariant, qne⟩
    have cap := bound.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hj 3))
    let b := pauliTensorBasis n
    exact ⟨d, hd, cap, binaryInvariantPullback b f q,
      binaryInvariantPullback_homogeneous b f homogeneous,
      binaryInvariantPullback_invariant b f equiv q invariant,
      (eval_binaryInvariantPullback b f q Y).trans_ne qne⟩

/-- A nonzero Pauli-fixed tensor has a nonvanishing grouped trace in a positive degree at most `2*n^3`. -/
theorem exists_pauli_groupedTrace {n : ℕ} (hn : 0 < n) (Y : MatrixTensor Qbar 2 n) (hne : Y ≠ 0)
    (fixedSwap : conjugateTensor Qbar n (pauliUnit (1, 0)) Y = Y)
    (fixedSign : conjugateTensor Qbar n (pauliUnit (0, 1)) Y = Y) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 2 * n^3 ∧
      ∃ σ : Equiv.Perm (Fin (d * n)), groupedTrace (n := 2) Qbar σ (fun _ => Y) ≠ 0 := by
  obtain ⟨d, hd, bound, p, homogeneous, invariant, nonzero⟩ :=
    exists_pauli_homogeneousInvariant hn Y hne fixedSwap fixedSign
  exact ⟨d, hd, bound, exists_groupedTrace_ne_zero Qbar (pauliTensorBasis n) p homogeneous invariant Y nonzero⟩

end Undec.SingleConstraint
