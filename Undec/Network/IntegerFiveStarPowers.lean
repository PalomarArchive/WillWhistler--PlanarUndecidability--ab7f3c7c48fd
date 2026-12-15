module

public import Undec.Network.IntegerFiveCubic
public import Mathlib.Data.Matrix.Mul

/-! Two eigenvalues of the four-cubic star distinguish its chain powers. -/

@[expose] public section

namespace Undec.IntegerFiveValues

open scoped BigOperators Matrix

private abbrev Pair := Fin 5 × Fin 5

/-- The four-cubic star transfer matrix over a coefficient ring. -/
def cubicStarMatrixOver (K : Type) [CommRing K] : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) K :=
  fun row col => ∑ u : Fin 5,
    (cubicEntry ![row.1, u, u] : K) * (cubicEntry ![row.2, u, u] : K) *
      ((cubicEntry ![col.1, u, u] : K) * (cubicEntry ![col.2, u, u] : K))

/-- The transfer matrix of a central equality with four two-wire cubic branches. -/
noncomputable def cubicStarMatrix : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) Qbar :=
  cubicStarMatrixOver Qbar

@[simp] theorem cubicStarMatrix_apply (row col : Fin 5 × Fin 5) :
    cubicStarMatrix row col = ∑ u : Fin 5,
      (cubicEntry ![row.1, u, u] : Qbar) * (cubicEntry ![row.2, u, u] : Qbar) *
        ((cubicEntry ![col.1, u, u] : Qbar) * (cubicEntry ![col.2, u, u] : Qbar)) := rfl

private def starVector (u : Fin 5) (i : Pair) : ℤ :=
  cubicEntry ![i.1, u, u] * cubicEntry ![i.2, u, u]

private def plusVector (i : Pair) : ℤ := ∑ u, starVector u i

private def minusVector (i : Pair) : ℤ := starVector 2 i - starVector 3 i

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem integer_eigenvectors :
    (∀ i, ((cubicStarMatrixOver ℤ) *ᵥ plusVector) i = 6 * plusVector i) ∧
      ∀ i, ((cubicStarMatrixOver ℤ) *ᵥ minusVector) i = 3 * minusVector i := by
  decide

private theorem cubicStarMatrix_eigenvector (v : Pair → ℤ) (ev : ℤ)
    (entry : ∀ i, ((cubicStarMatrixOver ℤ) *ᵥ v) i = ev * v i) :
    cubicStarMatrix *ᵥ (fun i => (v i : Qbar)) = (ev : Qbar) • (fun i => (v i : Qbar)) := by
  funext i
  have hi := congrArg (fun z : ℤ => (z : Qbar)) (entry i)
  simpa only [cubicStarMatrix, cubicStarMatrixOver, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul,
    Int.cast_id, Pi.smul_apply, smul_eq_mul] using hi

private theorem power_mulVec {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι K) {v : ι → K} {ev : K} (eigen : M *ᵥ v = ev • v) (n : ℕ) :
    (M ^ n) *ᵥ v = ev ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, eigen, smul_smul, pow_succ]

/-- The eigenvalues 6 and 3 have different ratios at every pair of distinct powers. -/
theorem cubicStarMatrix_pow_nonproportional {m n : ℕ} (ne : m ≠ n) (c : Qbar) :
    cubicStarMatrix ^ m ≠ c • cubicStarMatrix ^ n := by
  intro prop
  have test (v : Pair → Qbar) (ev : Qbar) (i : Pair) (nonzero : v i ≠ 0)
      (eigen : cubicStarMatrix *ᵥ v = ev • v) : ev ^ m = c * ev ^ n := by
    have h := congrArg (fun A : Matrix Pair Pair Qbar => (A *ᵥ v) i) prop
    simp only [Matrix.smul_mulVec, power_mulVec _ eigen, Pi.smul_apply, smul_eq_mul] at h
    exact mul_right_cancel₀ nonzero (h.trans (mul_assoc _ _ _).symm)
  have plus : plusVector (2, 2) = 2 := by decide
  have minus : minusVector (2, 2) = -1 := by decide
  have six := test (fun i => (plusVector i : Qbar)) 6 (2, 2) (by norm_num [plus])
    (by simpa using cubicStarMatrix_eigenvector _ 6 integer_eigenvectors.1)
  have three := test (fun i => (minusVector i : Qbar)) 3 (2, 2) (by norm_num [minus])
    (by simpa using cubicStarMatrix_eigenvector _ 3 integer_eigenvectors.2)
  have scaled (k : ℕ) : (6 : Qbar) ^ k = (2 : Qbar) ^ k * (3 : Qbar) ^ k := by
    rw [← mul_pow]
    norm_num
  rw [scaled m, scaled n, ← mul_assoc, mul_comm c, mul_assoc, ← three] at six
  have two := mul_right_cancel₀ (pow_ne_zero m (by norm_num : (3 : Qbar) ≠ 0)) six
  apply ne (Nat.pow_right_injective (by decide : 2 ≤ 2) ?_)
  exact_mod_cast two

end Undec.IntegerFiveValues
