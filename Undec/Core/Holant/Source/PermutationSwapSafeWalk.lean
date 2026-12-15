module

public import Undec.Core.Holant.Source.PermutationSwapOrbit

/-!
# Face-walk preservation through a target swap

Left-multiplication by a transposition changes a permutation step only
when its target is one of the two swapped points.  A finite old walk
whose positive intermediate targets avoid both points is therefore a
literal walk in the new permutation.  This is a cost-free certificate
for access to ports on one chosen side of a face split.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

variable {α : Type*} [DecidableEq α]

/-- An old permutation walk avoiding both swapped targets agrees
pointwise with the corresponding walk after the swap. -/
theorem swap_mul_pow_apply_eq_of_avoids
    (permutation : Equiv.Perm α)
    (firstTarget secondTarget start : α) (count : ℕ)
    (havoids : ∀ step : ℕ, 0 < step → step ≤ count →
      (permutation ^ step) start ≠ firstTarget ∧
        (permutation ^ step) start ≠ secondTarget) :
    ((Equiv.swap firstTarget secondTarget * permutation) ^ count)
        start =
      (permutation ^ count) start := by
  induction count with
  | zero => rfl
  | succ count ih =>
      have hprevious : ∀ step : ℕ, 0 < step → step ≤ count →
          (permutation ^ step) start ≠ firstTarget ∧
            (permutation ^ step) start ≠ secondTarget := by
        intro step hpositive hle
        exact havoids step hpositive (by omega)
      have hlast := havoids (count + 1) (by omega) (by omega)
      rw [pow_succ', Equiv.Perm.mul_apply,
        ih hprevious]
      change Equiv.swap firstTarget secondTarget
        (permutation ((permutation ^ count) start)) =
          (permutation ^ (count + 1)) start
      rw [show permutation ((permutation ^ count) start) =
          (permutation ^ (count + 1)) start by
        rw [pow_succ', Equiv.Perm.mul_apply]]
      exact Equiv.swap_apply_of_ne_of_ne hlast.1 hlast.2

/-- An old walk avoiding the two swap targets still certifies a
same-cycle relation after the transposition. -/
theorem sameCycle_swap_mul_of_safeWalk
    (permutation : Equiv.Perm α)
    (firstTarget secondTarget start finish : α) (count : ℕ)
    (hwalk : (permutation ^ count) start = finish)
    (havoids : ∀ step : ℕ, 0 < step → step ≤ count →
      (permutation ^ step) start ≠ firstTarget ∧
        (permutation ^ step) start ≠ secondTarget) :
    (Equiv.swap firstTarget secondTarget * permutation).SameCycle
      start finish := by
  refine ⟨(count : ℤ), ?_⟩
  rw [zpow_natCast,
    swap_mul_pow_apply_eq_of_avoids permutation
      firstTarget secondTarget start count havoids]
  exact hwalk

end Undec.Core.Holant.Source.Permutation
