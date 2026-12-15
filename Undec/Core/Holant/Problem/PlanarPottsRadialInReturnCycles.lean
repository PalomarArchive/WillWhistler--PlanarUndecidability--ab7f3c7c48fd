module

public import Undec.Core.Holant.Problem.PlanarPottsRadialOutReturnOrbitCount

/-!
# Incoming radial blue-return cycles

The incoming return is evaluated at a known blue successor. This
avoids a separate inverse table for the switched blue permutation.
The four equations below describe each interior four-cycle; boundary
slots belong to the remaining outer cycle.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- Evaluating the incoming return at a known blue successor. -/
theorem radialTileInReturn_at_finalPerm
    (k : ℕ) (hk : 0 < k) (slot : RadialTileSlot k) :
    radialTileInBlueReturnSlot k hk
        (radialTileFinalPerm k hk slot) =
      if radialTileSlotRedSide k hk slot = true then
        radialTileRedMate k hk slot
      else slot := by
  rw [radialTileInBlueReturnSlot_apply]
  simp

/-- First step of every interior incoming four-cycle. -/
theorem radialTileInReturn_inner_rowZero
    (k : ℕ) (hk : 0 < k)
    (a b : Fin (k - 1)) :
    radialTileInBlueReturnSlot k hk
      (⟨a.val + 1, by have := a.isLt; omega⟩,
        (0, ⟨b.val + 1, by have := b.isLt; omega⟩)) =
      (⟨a.val + 1, by have := a.isLt; omega⟩,
        (2, ⟨b.val + 1, by have := b.isLt; omega⟩)) := by
  let band : Fin k := ⟨a.val + 1, by have := a.isLt; omega⟩
  let position : Fin k := ⟨b.val + 1, by have := b.isLt; omega⟩
  have hfinal := radialTileFinalPerm_rowTwo k hk band position
  rw [← hfinal, radialTileInReturn_at_finalPerm]
  rw [radialTileSlotRedSide_rowTwo_positive,
    ite_eq_right (by decide)]

/-- Second step: the vertical red mate crosses to the preceding
band. -/
theorem radialTileInReturn_inner_rowTwo
    (k : ℕ) (hk : 0 < k)
    (a b : Fin (k - 1)) :
    radialTileInBlueReturnSlot k hk
      (⟨a.val + 1, by have := a.isLt; omega⟩,
        (2, ⟨b.val + 1, by have := b.isLt; omega⟩)) =
      (⟨a.val, by have := a.isLt; omega⟩,
        (1, ⟨b.val, by have := b.isLt; omega⟩)) := by
  let band : Fin k := ⟨a.val + 1, by have := a.isLt; omega⟩
  let position : Fin k := ⟨b.val, by have := b.isLt; omega⟩
  have hregular : position.val + 1 < k := by
    dsimp [position]
    have := b.isLt
    omega
  have hfinal := radialTileFinalPerm_rowZero_regular
    k hk band position hregular
  rw [← hfinal, radialTileInReturn_at_finalPerm]
  rw [radialTileSlotRedSide_rowZero_laterBand,
    show decide (position.val < k - 1) = true by
      simp [position, b.isLt], ite_eq_left rfl,
    radialTileRedMate_rowZero_laterBand]

/-- Third step: the horizontal row-three slot is the blue
predecessor of the row-one slot. -/
theorem radialTileInReturn_inner_rowOne
    (k : ℕ) (hk : 0 < k)
    (a b : Fin (k - 1)) :
    radialTileInBlueReturnSlot k hk
      (⟨a.val, by have := a.isLt; omega⟩,
        (1, ⟨b.val, by have := b.isLt; omega⟩)) =
      (⟨a.val, by have := a.isLt; omega⟩,
        (3, ⟨b.val + 1, by have := b.isLt; omega⟩)) := by
  let band : Fin k := ⟨a.val, by have := a.isLt; omega⟩
  let position : Fin k := ⟨b.val + 1, by have := b.isLt; omega⟩
  have hpositive : 0 < position.val := by
    dsimp [position]
    omega
  have hfinal := radialTileFinalPerm_rowThree_positive
    k hk band position hpositive
  have hb : (⟨position.val - 1, by omega⟩ : Fin k) =
      ⟨b.val, by have := b.isLt; omega⟩ := by
    apply Fin.ext
    change b.val + 1 - 1 = b.val
    omega
  rw [hb] at hfinal
  rw [← hfinal, radialTileInReturn_at_finalPerm]
  rw [radialTileSlotRedSide_rowThree_positive,
    ite_eq_right (by decide)]

/-- Fourth step: a regular horizontal mate, or the switched seam
at the last position, returns to the next band's row-zero slot. -/
theorem radialTileInReturn_inner_rowThree
    (k : ℕ) (hk : 0 < k)
    (a b : Fin (k - 1)) :
    radialTileInBlueReturnSlot k hk
      (⟨a.val, by have := a.isLt; omega⟩,
        (3, ⟨b.val + 1, by have := b.isLt; omega⟩)) =
      (⟨a.val + 1, by have := a.isLt; omega⟩,
        (0, ⟨b.val + 1, by have := b.isLt; omega⟩)) := by
  let band : Fin k := ⟨a.val, by have := a.isLt; omega⟩
  let nextBand : Fin k := ⟨a.val + 1, by have := a.isLt; omega⟩
  let position : Fin k := ⟨b.val + 1, by have := b.isLt; omega⟩
  change radialTileInBlueReturnSlot k hk
    (band, (3, position)) = (nextBand, (0, position))
  by_cases hregular : position.val + 1 < k
  · have hfinal := radialTileFinalPerm_rowOne_regular
      k hk band position hregular
    have hnext : radialBandSlotNext k hk (1, position) =
        (3, position) := by
      simp [radialBandSlotNext,
        show position.val ≠ 0 by dsimp [position]; omega]
    rw [hnext] at hfinal
    rw [← hfinal, radialTileInReturn_at_finalPerm]
    have hside : radialTileSlotRedSide k hk (band, (1, position)) =
        true := by
      have hinner : b.val + 1 < k - 1 := by
        dsimp [position] at hregular
        omega
      rw [show band =
          (⟨a.val, by have := a.isLt; omega⟩ : Fin k) from rfl,
        radialTileSlotRedSide_rowOne_nonfinalBand]
      simp [position, hinner]
    rw [hside, ite_eq_left rfl,
      radialTileRedMate_rowOne_nonfinalBand]
  · have hlastVal : position.val = k - 1 := by
      dsimp [position] at hregular ⊢
      have := b.isLt
      omega
    have hposition : position = ⟨k - 1, by omega⟩ :=
      Fin.ext hlastVal
    rw [hposition]
    have hpositive : 0 < nextBand.val := by
      dsimp [nextBand]
      omega
    have hfinal := radialTileFinalPerm_rowZero_last_laterBand
      k hk nextBand hpositive
    have htarget : radialTileSpecialRightTarget k hk
        (nextBand.val - 1) =
      (band, (3, ⟨k - 1, by omega⟩)) := by
      have hj : nextBand.val - 1 + 1 < k := by
        dsimp [nextBand]
        have := a.isLt
        omega
      simp only [radialTileSpecialRightTarget, dite_eq_left hj]
      apply Prod.ext
      · apply Fin.ext
        change a.val + 1 - 1 = a.val
        omega
      · rfl
    rw [htarget] at hfinal
    rw [← hfinal, radialTileInReturn_at_finalPerm]
    have hside : radialTileSlotRedSide k hk
        (nextBand, (0, ⟨k - 1, by omega⟩)) = false := by
      rw [show nextBand =
          (⟨a.val + 1, by have := a.isLt; omega⟩ : Fin k) from rfl,
        radialTileSlotRedSide_rowZero_laterBand]
      simp
    rw [hside, ite_eq_right (by decide)]

end Undec.Core.Holant.Problem
