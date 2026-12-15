module

public import Undec.Core.Holant.Problem.PlanarPottsRadialBoundaryLeafFace
public import Undec.Core.Holant.Problem.PlanarPottsRadialInOuterReturn

/-!
# Incoming returns between radial boundary ports

The incoming-blue return permutation visits consecutive boundary
ports in the order determined by the four sides. At a corner it takes
one return step. Between adjacent ports on a side it takes two steps.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem
open scoped Classical

/-- A boundary port specified by side and side index. -/
abbrev radialBoundarySidePort {k : ℕ} (side : Fin 4) (index : Fin k) :
    RadialBoundaryPort k := (side, index)

/-- The last side-two port turns to the first side-one port. -/
theorem radialTileInReturn_side2_to_side1
    (k : ℕ) (hk : 0 < k) :
    radialTileInBlueReturnSlot k hk
      (radialBoundaryPortSlot hk (radialBoundarySidePort 2 ⟨0, hk⟩)) =
    radialBoundaryPortSlot hk (radialBoundarySidePort 1 ⟨0, hk⟩) := by
  simpa [radialBoundarySidePort, radialBoundaryPortSlot] using
    radialTileInReturn_rowZero_zero k hk (⟨0, hk⟩ : Fin k)

/-- The last side-one port turns to the first side-zero port. -/
theorem radialTileInReturn_side1_to_side0
    (k : ℕ) (hk : 0 < k) :
    radialTileInBlueReturnSlot k hk
      (radialBoundaryPortSlot hk (radialBoundarySidePort 1 ⟨k - 1, by omega⟩)) =
    radialBoundaryPortSlot hk (radialBoundarySidePort 0 ⟨k - 1, by omega⟩) := by
  simpa [radialBoundarySidePort, radialBoundaryPortSlot,
    show k - (k - 1) - 1 = 0 by omega] using
    radialTileInReturn_rowTwo_zero_finalBand k hk
      (⟨k - 1, by omega⟩ : Fin k) rfl

/-- The last side-zero port turns to the first side-three port. -/
theorem radialTileInReturn_side0_to_side3
    (k : ℕ) (hk : 0 < k) :
    radialTileInBlueReturnSlot k hk
      (radialBoundaryPortSlot hk (radialBoundarySidePort 0 ⟨0, hk⟩)) =
    radialBoundaryPortSlot hk (radialBoundarySidePort 3 ⟨0, hk⟩) := by
  simpa [radialBoundarySidePort, radialBoundaryPortSlot] using
    radialTileInReturn_rowOne_last k hk
      (⟨k - 1, by omega⟩ : Fin k)

/-- The last side-three port turns to the first side-two port. -/
theorem radialTileInReturn_side3_to_side2
    (k : ℕ) (hk : 0 < k) :
    radialTileInBlueReturnSlot k hk
      (radialBoundaryPortSlot hk (radialBoundarySidePort 3 ⟨k - 1, by omega⟩)) =
    radialBoundaryPortSlot hk (radialBoundarySidePort 2 ⟨k - 1, by omega⟩) := by
  simpa [radialBoundarySidePort, radialBoundaryPortSlot,
    show k - (k - 1) - 1 = 0 by omega] using
    radialTileInReturn_rowThree_zero_firstBand k hk

/-- Side-one indices increase between consecutive ports. -/
theorem radialTileInReturn_side1_adjacent
    (k : ℕ) (hk : 0 < k) (a : Fin (k - 1)) :
    radialTileInBlueReturnSlot k hk
      (radialTileInBlueReturnSlot k hk
        (radialBoundaryPortSlot hk
          (radialBoundarySidePort 1 ⟨a.val, by have := a.isLt; omega⟩))) =
    radialBoundaryPortSlot hk
      (radialBoundarySidePort 1 ⟨a.val + 1, by have := a.isLt; omega⟩) := by
  simpa [radialBoundarySidePort, radialBoundaryPortSlot] using
    (calc
      radialTileInBlueReturnSlot k hk
          (radialTileInBlueReturnSlot k hk
            ((⟨a.val, by have := a.isLt; omega⟩ : Fin k),
              (2, ⟨0, hk⟩))) =
          radialTileInBlueReturnSlot k hk
            (⟨a.val + 1, by have := a.isLt; omega⟩,
              (0, ⟨0, hk⟩)) := by
            rw [radialTileInReturn_rowTwo_zero_nonfinalBand k hk _
              (by change a.val + 1 < k; have := a.isLt; omega)]
      _ = (⟨a.val + 1, by have := a.isLt; omega⟩,
              (2, ⟨0, hk⟩)) :=
            radialTileInReturn_rowZero_zero k hk _)

/-- Side-two indices decrease between consecutive ports. -/
theorem radialTileInReturn_side2_adjacent
    (k : ℕ) (hk : 0 < k) (b : Fin (k - 1)) :
    radialTileInBlueReturnSlot k hk
      (radialTileInBlueReturnSlot k hk
        (radialBoundaryPortSlot hk
          (radialBoundarySidePort 2 ⟨b.val + 1, by have := b.isLt; omega⟩))) =
    radialBoundaryPortSlot hk
      (radialBoundarySidePort 2 ⟨b.val, by have := b.isLt; omega⟩) := by
  simpa [radialBoundarySidePort, radialBoundaryPortSlot] using
    (calc
      radialTileInBlueReturnSlot k hk
          (radialTileInBlueReturnSlot k hk
            ((⟨0, hk⟩ : Fin k),
              (0, ⟨b.val + 1, by have := b.isLt; omega⟩))) =
          radialTileInBlueReturnSlot k hk
            (⟨0, hk⟩,
              (2, ⟨b.val + 1, by have := b.isLt; omega⟩)) := by
            rw [radialTileInReturn_rowZero_firstBand]
      _ = (⟨0, hk⟩,
              (0, ⟨b.val, by have := b.isLt; omega⟩)) := by
            rw [radialTileInReturn_rowTwo_firstBand_positive
              k hk _ (by change 0 < b.val + 1; omega)]
            apply Prod.ext
            · rfl
            · apply Prod.ext
              · rfl
              · apply Fin.ext
                dsimp)

/-- Side-zero indices decrease between consecutive ports. -/
theorem radialTileInReturn_side0_adjacent
    (k : ℕ) (hk : 0 < k) (b : Fin (k - 1)) :
    radialTileInBlueReturnSlot k hk
      (radialTileInBlueReturnSlot k hk
        (radialBoundaryPortSlot hk
          (radialBoundarySidePort 0 ⟨k - b.val - 1, by have := b.isLt; omega⟩))) =
    radialBoundaryPortSlot hk
      (radialBoundarySidePort 0 ⟨k - (b.val + 1) - 1,
        by have := b.isLt; omega⟩) := by
  have hsource : k - (k - b.val - 1) - 1 = b.val := by
    have := b.isLt
    omega
  have htarget : k - (k - (b.val + 1) - 1) - 1 = b.val + 1 := by
    have := b.isLt
    omega
  simpa [radialBoundarySidePort, radialBoundaryPortSlot,
    hsource, htarget] using
    (calc
      radialTileInBlueReturnSlot k hk
          (radialTileInBlueReturnSlot k hk
            ((⟨k - 1, by omega⟩ : Fin k),
              (1, ⟨b.val, by have := b.isLt; omega⟩))) =
          radialTileInBlueReturnSlot k hk
            (⟨k - 1, by omega⟩,
              (3, ⟨b.val + 1, by have := b.isLt; omega⟩)) := by
            rw [radialTileInReturn_rowOne_regular k hk _ b]
      _ = (⟨k - 1, by omega⟩,
              (1, ⟨b.val + 1, by have := b.isLt; omega⟩)) := by
            exact radialTileInReturn_rowThree_positive_finalBand
              k hk _ _ rfl
              (by change 0 < b.val + 1; omega))

/-- Side-three indices increase between consecutive ports. -/
theorem radialTileInReturn_side3_adjacent
    (k : ℕ) (hk : 0 < k) (b : Fin (k - 1)) :
    radialTileInBlueReturnSlot k hk
      (radialTileInBlueReturnSlot k hk
        (radialBoundaryPortSlot hk
          (radialBoundarySidePort 3 ⟨b.val, by have := b.isLt; omega⟩))) =
    radialBoundaryPortSlot hk
      (radialBoundarySidePort 3 ⟨b.val + 1, by have := b.isLt; omega⟩) := by
  have hband : 0 < k - b.val - 1 := by
    have := b.isLt
    omega
  have hprev : k - b.val - 1 - 1 = k - (b.val + 1) - 1 := by
    have := b.isLt
    omega
  simpa [radialBoundarySidePort, radialBoundaryPortSlot, hprev] using
    (calc
      radialTileInBlueReturnSlot k hk
          (radialTileInBlueReturnSlot k hk
            ((⟨k - b.val - 1,
                by have := b.isLt; omega⟩ : Fin k),
              (3, ⟨0, hk⟩))) =
          radialTileInBlueReturnSlot k hk
            (⟨k - b.val - 1 - 1, by omega⟩,
              (1, ⟨k - 1, by omega⟩)) := by
            rw [radialTileInReturn_rowThree_zero_laterBand
              k hk _ (by change 0 < k - b.val - 1; exact hband)]
      _ = (⟨k - b.val - 1 - 1, by omega⟩,
              (3, ⟨0, hk⟩)) :=
            radialTileInReturn_rowOne_last k hk _)

end Undec.Core.Holant.Problem
