module

public import Undec.Core.Holant.Problem.PlanarPottsRadialBoundaryPortSuccessor
public import Undec.Core.Holant.Problem.PlanarPottsRadialBoundaryIntermediateSlots

/-!
# Incoming returns on oriented radial boundary blocks

The incoming-blue return follows the four oriented side blocks of the
radial tile. A corner takes one return step, and an adjacent pair on a
side takes two return steps.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- Consecutive ports on the first block take two incoming returns. -/
theorem radialTileInReturn_block0_adjacent (k : ℕ) (hk : 0 < k) (i : Fin (k - 1)) :
    radialTileInBlueReturnSlot k hk
      (radialTileInBlueReturnSlot k hk
        (radialBoundaryPortSlot hk
          (radialBoundaryBlockPortEquiv k
            (⟨0, by decide⟩, ⟨i.val, by have := i.isLt; omega⟩)))) =
    radialBoundaryPortSlot hk
      (radialBoundaryBlockPortEquiv k
        (⟨0, by decide⟩, ⟨i.val + 1, by have := i.isLt; omega⟩)) := by
  simpa [radialBoundaryBlockPortEquiv, radialBoundarySidePort] using
    radialTileInReturn_side1_adjacent k hk i

/-- Consecutive ports on the second block take two incoming returns. -/
theorem radialTileInReturn_block1_adjacent (k : ℕ) (hk : 0 < k) (i : Fin (k - 1)) :
    radialTileInBlueReturnSlot k hk
      (radialTileInBlueReturnSlot k hk
        (radialBoundaryPortSlot hk
          (radialBoundaryBlockPortEquiv k
            (⟨1, by decide⟩, ⟨i.val, by have := i.isLt; omega⟩)))) =
    radialBoundaryPortSlot hk
      (radialBoundaryBlockPortEquiv k
        (⟨1, by decide⟩, ⟨i.val + 1, by have := i.isLt; omega⟩)) := by
  simpa [radialBoundaryBlockPortEquiv, radialBoundarySidePort,
    Fin.rev, Nat.sub_sub] using
    radialTileInReturn_side0_adjacent k hk i

/-- Consecutive ports on the third block take two incoming returns. -/
theorem radialTileInReturn_block2_adjacent (k : ℕ) (hk : 0 < k) (i : Fin (k - 1)) :
    radialTileInBlueReturnSlot k hk
      (radialTileInBlueReturnSlot k hk
        (radialBoundaryPortSlot hk
          (radialBoundaryBlockPortEquiv k
            (⟨2, by decide⟩, ⟨i.val, by have := i.isLt; omega⟩)))) =
    radialBoundaryPortSlot hk
      (radialBoundaryBlockPortEquiv k
        (⟨2, by decide⟩, ⟨i.val + 1, by have := i.isLt; omega⟩)) := by
  simpa [radialBoundaryBlockPortEquiv, radialBoundarySidePort] using
    radialTileInReturn_side3_adjacent k hk i

/-- Consecutive ports on the fourth block take two incoming returns. -/
theorem radialTileInReturn_block3_adjacent (k : ℕ) (hk : 0 < k) (i : Fin (k - 1)) :
    radialTileInBlueReturnSlot k hk
      (radialTileInBlueReturnSlot k hk
        (radialBoundaryPortSlot hk
          (radialBoundaryBlockPortEquiv k
            (⟨3, by decide⟩, ⟨i.val, by have := i.isLt; omega⟩)))) =
    radialBoundaryPortSlot hk
      (radialBoundaryBlockPortEquiv k
        (⟨3, by decide⟩, ⟨i.val + 1, by have := i.isLt; omega⟩)) := by
  have hsrc :
      (⟨i.rev.val + 1, by have := i.isLt; omega⟩ : Fin k) =
        (⟨i.val, by have := i.isLt; omega⟩ : Fin k).rev := by
    apply Fin.ext
    simp [Fin.val_rev]
    have := i.isLt
    omega
  have hdst :
      (⟨i.rev.val, by have := i.isLt; omega⟩ : Fin k) =
        (⟨i.val + 1, by have := i.isLt; omega⟩ : Fin k).rev := by
    apply Fin.ext
    simp [Fin.val_rev]
    have := i.isLt
    omega
  have h := radialTileInReturn_side2_adjacent k hk i.rev
  rw [hsrc, hdst] at h
  simpa [radialBoundaryBlockPortEquiv, radialBoundarySidePort] using h

/-- The first corner crosses from block zero to block one. -/
theorem radialTileInReturn_block0_corner (k : ℕ) (hk : 0 < k) :
    radialTileInBlueReturnSlot k hk
      (radialBoundaryPortSlot hk
        (radialBoundaryBlockPortEquiv k
          (⟨0, by decide⟩, ⟨k - 1, by omega⟩))) =
    radialBoundaryPortSlot hk
      (radialBoundaryBlockPortEquiv k
        (⟨1, by decide⟩, ⟨0, hk⟩)) := by
  have hzero : (⟨0, hk⟩ : Fin k).rev = ⟨k - 1, by omega⟩ := by
    apply Fin.ext
    simp [Fin.val_rev]
  have hlast : (⟨k - 1, by omega⟩ : Fin k).rev = ⟨0, hk⟩ := by
    apply Fin.ext
    simp [Fin.val_rev]
    omega
  simpa [radialBoundaryBlockPortEquiv, radialBoundarySidePort,
    hzero, hlast] using
    radialTileInReturn_side1_to_side0 k hk

/-- The second corner crosses from block one to block two. -/
theorem radialTileInReturn_block1_corner (k : ℕ) (hk : 0 < k) :
    radialTileInBlueReturnSlot k hk
      (radialBoundaryPortSlot hk
        (radialBoundaryBlockPortEquiv k
          (⟨1, by decide⟩, ⟨k - 1, by omega⟩))) =
    radialBoundaryPortSlot hk
      (radialBoundaryBlockPortEquiv k
        (⟨2, by decide⟩, ⟨0, hk⟩)) := by
  have hzero : (⟨0, hk⟩ : Fin k).rev = ⟨k - 1, by omega⟩ := by
    apply Fin.ext
    simp [Fin.val_rev]
  have hlast : (⟨k - 1, by omega⟩ : Fin k).rev = ⟨0, hk⟩ := by
    apply Fin.ext
    simp [Fin.val_rev]
    omega
  simpa [radialBoundaryBlockPortEquiv, radialBoundarySidePort,
    hzero, hlast] using
    radialTileInReturn_side0_to_side3 k hk

/-- The third corner crosses from block two to block three. -/
theorem radialTileInReturn_block2_corner (k : ℕ) (hk : 0 < k) :
    radialTileInBlueReturnSlot k hk
      (radialBoundaryPortSlot hk
        (radialBoundaryBlockPortEquiv k
          (⟨2, by decide⟩, ⟨k - 1, by omega⟩))) =
    radialBoundaryPortSlot hk
      (radialBoundaryBlockPortEquiv k
        (⟨3, by decide⟩, ⟨0, hk⟩)) := by
  have hzero : (⟨0, hk⟩ : Fin k).rev = ⟨k - 1, by omega⟩ := by
    apply Fin.ext
    simp [Fin.val_rev]
  have hlast : (⟨k - 1, by omega⟩ : Fin k).rev = ⟨0, hk⟩ := by
    apply Fin.ext
    simp [Fin.val_rev]
    omega
  simpa [radialBoundaryBlockPortEquiv, radialBoundarySidePort,
    hzero, hlast] using
    radialTileInReturn_side3_to_side2 k hk

/-- The fourth corner wraps from block three to block zero. -/
theorem radialTileInReturn_block3_corner (k : ℕ) (hk : 0 < k) :
    radialTileInBlueReturnSlot k hk
      (radialBoundaryPortSlot hk
        (radialBoundaryBlockPortEquiv k
          (⟨3, by decide⟩, ⟨k - 1, by omega⟩))) =
    radialBoundaryPortSlot hk
      (radialBoundaryBlockPortEquiv k
        (⟨0, by decide⟩, ⟨0, hk⟩)) := by
  have hzero : (⟨0, hk⟩ : Fin k).rev = ⟨k - 1, by omega⟩ := by
    apply Fin.ext
    simp [Fin.val_rev]
  have hlast : (⟨k - 1, by omega⟩ : Fin k).rev = ⟨0, hk⟩ := by
    apply Fin.ext
    simp [Fin.val_rev]
    omega
  simpa [radialBoundaryBlockPortEquiv, radialBoundarySidePort,
    hzero, hlast] using
    radialTileInReturn_side2_to_side1 k hk

end Undec.Core.Holant.Problem
