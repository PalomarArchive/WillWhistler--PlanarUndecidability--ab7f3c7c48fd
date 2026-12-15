module

public import Undec.Core.Holant.Problem.PlanarPottsRadialBoundaryPortCycle

/-!
# Successor equations for radial boundary ports

The four oriented side blocks are consecutive in the cyclic order.
Within each block the side index increases, and its last port passes
to the first port of the following block.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- Consecutive indices within one oriented side block. -/
theorem radialBoundaryNext_block_adjacent
    (k : ℕ) (hk : 0 < k) (block : Fin 4) (index : Fin (k - 1)) :
    radialBoundaryNext k
      (radialBoundaryBlockPortEquiv k
        (block, ⟨index.val, by have := index.isLt; omega⟩)) =
    radialBoundaryBlockPortEquiv k
      (block, ⟨index.val + 1, by have := index.isLt; omega⟩) := by
  apply (radialBoundaryOrderEquiv k).symm.injective
  simp only [radialBoundaryNext, radialBoundaryOrderEquiv,
    Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.apply_symm_apply, Equiv.symm_apply_apply] at *
  change finRotate (4 * k)
      ((finProdFinEquiv (m := 4) (n := k))
        (block, ⟨index.val, by have := index.isLt; omega⟩)) =
    (finProdFinEquiv (m := 4) (n := k))
      (block, ⟨index.val + 1, by have := index.isLt; omega⟩)
  apply Fin.ext
  simp [finRotate_apply, Fin.add_def, finProdFinEquiv]
  have hbound : index.val + k * block.val + 1 < 4 * k := by
    fin_cases block <;> simp at * <;> omega
  rw [Nat.mod_eq_of_lt hbound]
  omega

/-- The last port of each nonfinal block passes to the next block. -/
theorem radialBoundaryNext_block_corner
    (k : ℕ) (hk : 0 < k) (block : Fin 3) :
    radialBoundaryNext k
      (radialBoundaryBlockPortEquiv k
        (⟨block.val, by have := block.isLt; omega⟩,
          ⟨k - 1, by omega⟩)) =
    radialBoundaryBlockPortEquiv k
      (⟨block.val + 1, by have := block.isLt; omega⟩,
        ⟨0, hk⟩) := by
  apply (radialBoundaryOrderEquiv k).symm.injective
  simp only [radialBoundaryNext, radialBoundaryOrderEquiv,
    Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.apply_symm_apply, Equiv.symm_apply_apply] at *
  change finRotate (4 * k)
      ((finProdFinEquiv (m := 4) (n := k))
        (⟨block.val, by have := block.isLt; omega⟩,
          ⟨k - 1, by omega⟩)) =
    (finProdFinEquiv (m := 4) (n := k))
      (⟨block.val + 1, by have := block.isLt; omega⟩,
        ⟨0, hk⟩)
  apply Fin.ext
  simp [finRotate_apply, Fin.add_def, finProdFinEquiv]
  have hbound : k - 1 + k * block.val + 1 < 4 * k := by
    fin_cases block <;> simp at * <;> omega
  rw [Nat.mod_eq_of_lt hbound]
  fin_cases block <;> simp at * <;> omega

/-- The last block wraps around to the first. -/
theorem radialBoundaryNext_block_wrap
    (k : ℕ) (hk : 0 < k) :
    radialBoundaryNext k
      (radialBoundaryBlockPortEquiv k
        (⟨3, by decide⟩, ⟨k - 1, by omega⟩)) =
    radialBoundaryBlockPortEquiv k (⟨0, by decide⟩, ⟨0, hk⟩) := by
  apply (radialBoundaryOrderEquiv k).symm.injective
  simp only [radialBoundaryNext, radialBoundaryOrderEquiv,
    Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.apply_symm_apply, Equiv.symm_apply_apply] at *
  change finRotate (4 * k)
      ((finProdFinEquiv (m := 4) (n := k))
        (⟨3, by decide⟩, ⟨k - 1, by omega⟩)) =
    (finProdFinEquiv (m := 4) (n := k))
      (⟨0, by decide⟩, ⟨0, hk⟩)
  apply Fin.ext
  simp [finRotate_apply, Fin.add_def, finProdFinEquiv]
  have hfour : k - 1 + k * 3 + 1 = 4 * k := by omega
  rw [hfour, Nat.mod_self]

end Undec.Core.Holant.Problem
