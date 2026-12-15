module

public import Undec.Core.Holant.Problem.PlanarPottsRadialBoundaryPhysicalBlocks

/-!
# Boundary-free intermediate returns in radial side blocks

Each two-step transition between adjacent ports passes through an
internal red endpoint. These equations identify the intermediate slot
from the oriented port index.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- The intermediate incoming return at this side block is not a boundary port. -/
theorem radialTileInReturn_block0_intermediate_not_boundary (k : ℕ) (hk : 0 < k) (i : Fin (k - 1)) :
    ¬radialTileIsBoundarySlot k hk
      (radialTileInBlueReturnSlot k hk
        (radialBoundaryPortSlot hk
          (radialBoundaryBlockPortEquiv k
            (⟨0, by decide⟩, ⟨i.val, by have := i.isLt; omega⟩)))) := by
  have hstep :
      radialTileInBlueReturnSlot k hk
        (radialBoundaryPortSlot hk
          (radialBoundaryBlockPortEquiv k
            (⟨0, by decide⟩, ⟨i.val, by have := i.isLt; omega⟩))) =
      (⟨i.val + 1, by have := i.isLt; omega⟩,
        (0, ⟨0, hk⟩)) := by
    change radialTileInBlueReturnSlot k hk
      ((⟨i.val, by have := i.isLt; omega⟩ : Fin k),
        (2, ⟨0, hk⟩)) = _
    exact radialTileInReturn_rowTwo_zero_nonfinalBand k hk
        (⟨i.val, by have := i.isLt; omega⟩ : Fin k)
        (by change i.val + 1 < k; have := i.isLt; omega)
  rw [hstep]
  exact radialTileInReturn_side1_intermediate_not_boundary k hk i

/-- The intermediate incoming return at this side block is not a boundary port. -/
theorem radialTileInReturn_block1_intermediate_not_boundary (k : ℕ) (hk : 0 < k) (i : Fin (k - 1)) :
    ¬radialTileIsBoundarySlot k hk
      (radialTileInBlueReturnSlot k hk
        (radialBoundaryPortSlot hk
          (radialBoundaryBlockPortEquiv k
            (⟨1, by decide⟩, ⟨i.val, by have := i.isLt; omega⟩)))) := by
  have hslot :
      radialBoundaryPortSlot hk
        (radialBoundaryBlockPortEquiv k
          (⟨1, by decide⟩, ⟨i.val, by have := i.isLt; omega⟩)) =
      (⟨k - 1, by omega⟩,
        (1, ⟨i.val, by have := i.isLt; omega⟩)) := by
    apply Prod.ext
    · simp [radialBoundaryPortSlot, radialBoundaryBlockPortEquiv]
    · apply Prod.ext
      · simp [radialBoundaryPortSlot, radialBoundaryBlockPortEquiv]
      · apply Fin.ext
        simp [radialBoundaryPortSlot, radialBoundaryBlockPortEquiv,
          Fin.val_rev]
        have := i.isLt
        omega
  have hstep :
      radialTileInBlueReturnSlot k hk
        (radialBoundaryPortSlot hk
          (radialBoundaryBlockPortEquiv k
            (⟨1, by decide⟩, ⟨i.val, by have := i.isLt; omega⟩))) =
      (⟨k - 1, by omega⟩,
        (3, ⟨i.val + 1, by have := i.isLt; omega⟩)) := by
    rw [hslot]
    exact radialTileInReturn_rowOne_regular k hk
      (⟨k - 1, by omega⟩ : Fin k) i
  rw [hstep]
  exact radialTileInReturn_side0_intermediate_not_boundary k hk i

/-- The intermediate incoming return at this side block is not a boundary port. -/
theorem radialTileInReturn_block2_intermediate_not_boundary (k : ℕ) (hk : 0 < k) (i : Fin (k - 1)) :
    ¬radialTileIsBoundarySlot k hk
      (radialTileInBlueReturnSlot k hk
        (radialBoundaryPortSlot hk
          (radialBoundaryBlockPortEquiv k
            (⟨2, by decide⟩, ⟨i.val, by have := i.isLt; omega⟩)))) := by
  have hstep :
      radialTileInBlueReturnSlot k hk
        (radialBoundaryPortSlot hk
          (radialBoundaryBlockPortEquiv k
            (⟨2, by decide⟩, ⟨i.val, by have := i.isLt; omega⟩))) =
      (⟨k - i.val - 1 - 1, by have := i.isLt; omega⟩,
        (1, ⟨k - 1, by omega⟩)) := by
    change radialTileInBlueReturnSlot k hk
      ((⟨k - i.val - 1, by have := i.isLt; omega⟩ : Fin k),
        (3, ⟨0, hk⟩)) = _
    exact radialTileInReturn_rowThree_zero_laterBand k hk
        (⟨k - i.val - 1, by have := i.isLt; omega⟩ : Fin k)
        (by change 0 < k - i.val - 1; have := i.isLt; omega)
  rw [hstep]
  exact radialTileInReturn_side3_intermediate_not_boundary k hk i

/-- The intermediate incoming return at this side block is not a boundary port. -/
theorem radialTileInReturn_block3_intermediate_not_boundary (k : ℕ) (hk : 0 < k) (i : Fin (k - 1)) :
    ¬radialTileIsBoundarySlot k hk
      (radialTileInBlueReturnSlot k hk
        (radialBoundaryPortSlot hk
          (radialBoundaryBlockPortEquiv k
            (⟨3, by decide⟩, ⟨i.val, by have := i.isLt; omega⟩)))) := by
  have hslot :
      radialBoundaryPortSlot hk
        (radialBoundaryBlockPortEquiv k
          (⟨3, by decide⟩, ⟨i.val, by have := i.isLt; omega⟩)) =
      (⟨0, hk⟩, (0, (⟨i.val, by have := i.isLt; omega⟩ : Fin k).rev)) := by
    rfl
  have hidx :
      (⟨i.val, by have := i.isLt; omega⟩ : Fin k).rev =
      (⟨i.rev.val + 1,
        by have := (i.rev : Fin (k - 1)).isLt; omega⟩ : Fin k) := by
    apply Fin.ext
    simp [Fin.val_rev]
    have := i.isLt
    omega
  have hstep :
      radialTileInBlueReturnSlot k hk
        (radialBoundaryPortSlot hk
          (radialBoundaryBlockPortEquiv k
            (⟨3, by decide⟩, ⟨i.val, by have := i.isLt; omega⟩))) =
      (⟨0, hk⟩,
        (2, ⟨(i.rev : Fin (k - 1)).val + 1,
          by have := (i.rev : Fin (k - 1)).isLt; omega⟩)) := by
    rw [hslot, hidx]
    exact radialTileInReturn_rowZero_firstBand k hk
      (⟨i.rev.val + 1,
        by have := (i.rev : Fin (k - 1)).isLt; omega⟩ : Fin k)
  rw [hstep]
  exact radialTileInReturn_side2_intermediate_not_boundary k hk i.rev

end Undec.Core.Holant.Problem
