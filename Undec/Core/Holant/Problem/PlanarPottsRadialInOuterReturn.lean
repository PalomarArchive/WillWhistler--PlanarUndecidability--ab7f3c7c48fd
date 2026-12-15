module

public import Undec.Core.Holant.Problem.PlanarPottsRadialInReturnCycles

/-!
# Incoming return along the radial tile boundary

The complement of the interior incoming four-cycles consists of
boundary slots. These local transition equations describe the long
outer orbit, including its width-one degeneracy.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- Every band's first row-one slot has blue successor in row two.
The width-one case is the final-band seam. -/
theorem radialTileFinalPerm_rowOne_zero
    (k : ℕ) (hk : 0 < k) (band : Fin k) :
    radialTileFinalPerm k hk (band, (1, ⟨0, hk⟩)) =
      (band, (2, ⟨0, hk⟩)) := by
  by_cases hwide : 1 < k
  · have hregular : (⟨0, hk⟩ : Fin k).val + 1 < k := by
      simpa using hwide
    rw [radialTileFinalPerm_rowOne_regular k hk band _ hregular]
    simp [radialBandSlotNext]
  · have hone : k = 1 := by omega
    subst k
    have hband : band = 0 := Subsingleton.elim _ _
    subst band
    have hlast : (0 : Fin 1).val = 1 - 1 := by decide
    have hseam := radialTileFinalPerm_rowOne_last_finalBand
      1 (by decide) (0 : Fin 1) hlast
    simpa [radialTileSlotNextPerm_apply,
      radialBandSlotNext] using hseam

/-- The first row-zero slot returns to row two in the same band. -/
theorem radialTileInReturn_rowZero_zero
    (k : ℕ) (hk : 0 < k) (band : Fin k) :
    radialTileInBlueReturnSlot k hk
      (band, (0, ⟨0, hk⟩)) =
      (band, (2, ⟨0, hk⟩)) := by
  rw [← radialTileFinalPerm_rowTwo k hk band ⟨0, hk⟩,
    radialTileInReturn_at_finalPerm,
    radialTileSlotRedSide_rowTwo_zero, ite_eq_left rfl,
    radialTileRedMate_rowTwo_zero]

/-- The first row-two slot of a nonfinal band crosses its vertical
red mate to the next band. -/
theorem radialTileInReturn_rowTwo_zero_nonfinalBand
    (k : ℕ) (hk : 0 < k)
    (band : Fin k) (hband : band.val + 1 < k) :
    radialTileInBlueReturnSlot k hk
      (band, (2, ⟨0, hk⟩)) =
      (⟨band.val + 1, hband⟩, (0, ⟨0, hk⟩)) := by
  rw [← radialTileFinalPerm_rowOne_zero k hk band,
    radialTileInReturn_at_finalPerm]
  let a : Fin (k - 1) := ⟨band.val, by omega⟩
  have hbandEq :
      (⟨a.val, by have := a.isLt; omega⟩ : Fin k) = band :=
    Fin.ext rfl
  have hside : radialTileSlotRedSide k hk
      (band, (1, ⟨0, hk⟩)) = true := by
    have h := radialTileSlotRedSide_rowOne_nonfinalBand
      k hk a ⟨0, hk⟩
    simp only [hbandEq] at h
    simpa [show 0 < k - 1 by omega] using h
  have hmate : radialTileRedMate k hk
      (band, (1, ⟨0, hk⟩)) =
      (⟨a.val + 1, by have := a.isLt; omega⟩,
        (0, ⟨0, hk⟩)) := by
    simpa only [hbandEq] using
      radialTileRedMate_rowOne_nonfinalBand k hk a ⟨0, hk⟩
  rw [hside, ite_eq_left rfl, hmate]

/-- At the final band, the first row-two slot turns into the first
row-one boundary slot. -/
theorem radialTileInReturn_rowTwo_zero_finalBand
    (k : ℕ) (hk : 0 < k)
    (band : Fin k) (hband : band.val = k - 1) :
    radialTileInBlueReturnSlot k hk
      (band, (2, ⟨0, hk⟩)) =
      (band, (1, ⟨0, hk⟩)) := by
  rw [← radialTileFinalPerm_rowOne_zero k hk band,
    radialTileInReturn_at_finalPerm]
  have hbandEq : band = ⟨k - 1, by omega⟩ := Fin.ext hband
  rw [hbandEq, radialTileSlotRedSide_rowOne_finalBand,
    ite_eq_left rfl, radialTileRedMate_rowOne_finalBand]

/-- A row-one slot before the last position returns to row three
at the following position, in every band. -/
theorem radialTileInReturn_rowOne_regular
    (k : ℕ) (hk : 0 < k) (band : Fin k)
    (position : Fin (k - 1)) :
    radialTileInBlueReturnSlot k hk
      (band, (1, ⟨position.val, by have := position.isLt; omega⟩)) =
      (band, (3, ⟨position.val + 1,
        by have := position.isLt; omega⟩)) := by
  let next : Fin k :=
    ⟨position.val + 1, by have := position.isLt; omega⟩
  have hpositive : 0 < next.val := by dsimp [next]; omega
  have hfinal := radialTileFinalPerm_rowThree_positive
    k hk band next hpositive
  have hposition :
      (⟨next.val - 1, by omega⟩ : Fin k) =
        ⟨position.val, by have := position.isLt; omega⟩ := by
    apply Fin.ext
    change position.val + 1 - 1 = position.val
    omega
  rw [hposition] at hfinal
  rw [← hfinal, radialTileInReturn_at_finalPerm,
    radialTileSlotRedSide_rowThree_positive,
    ite_eq_right (by decide)]

/-- The last row-one slot returns to the row-three boundary port. -/
theorem radialTileInReturn_rowOne_last
    (k : ℕ) (hk : 0 < k) (band : Fin k) :
    radialTileInBlueReturnSlot k hk
      (band, (1, ⟨k - 1, by omega⟩)) =
      (band, (3, ⟨0, hk⟩)) := by
  rw [← radialTileFinalPerm_rowThree_zero k hk band,
    radialTileInReturn_at_finalPerm,
    radialTileSlotRedSide_rowThree_zero,
    ite_eq_left rfl, radialTileRedMate_rowThree_zero]

/-- In the final band, every positive row-three slot returns to
row one of the same position. -/
theorem radialTileInReturn_rowThree_positive_finalBand
    (k : ℕ) (hk : 0 < k) (band position : Fin k)
    (hband : band.val = k - 1)
    (hposition : 0 < position.val) :
    radialTileInBlueReturnSlot k hk
      (band, (3, position)) =
      (band, (1, position)) := by
  have hfinal : radialTileFinalPerm k hk
      (band, (1, position)) = (band, (3, position)) := by
    by_cases hregular : position.val + 1 < k
    · rw [radialTileFinalPerm_rowOne_regular k hk band position hregular]
      simp [radialBandSlotNext,
        Nat.ne_of_gt hposition]
    · have hlast : position = ⟨k - 1, by omega⟩ :=
        Fin.ext (by
          change position.val = k - 1
          have := position.isLt
          omega)
      rw [hlast,
        radialTileFinalPerm_rowOne_last_finalBand k hk band hband,
        radialTileSlotNextPerm_apply]
      have hnonzero : k - 1 ≠ 0 := by
        have hp := hposition
        rw [hlast] at hp
        omega
      simp [radialBandSlotNext, hnonzero]
  rw [← hfinal, radialTileInReturn_at_finalPerm]
  have hbandEq : band = ⟨k - 1, by omega⟩ := Fin.ext hband
  rw [hbandEq, radialTileSlotRedSide_rowOne_finalBand,
    ite_eq_left rfl, radialTileRedMate_rowOne_finalBand]

/-- The zero-position row-three boundary slot of a later band
returns to the previous band's last row-one slot. -/
theorem radialTileInReturn_rowThree_zero_laterBand
    (k : ℕ) (hk : 0 < k)
    (band : Fin k) (hband : 0 < band.val) :
    radialTileInBlueReturnSlot k hk
      (band, (3, ⟨0, hk⟩)) =
      (⟨band.val - 1, by omega⟩,
        (1, ⟨k - 1, by omega⟩)) := by
  let previous : Fin k := ⟨band.val - 1, by omega⟩
  have hprevious : previous.val + 1 < k := by
    dsimp [previous]
    have := band.isLt
    omega
  have hbandEq :
      (⟨previous.val + 1, hprevious⟩ : Fin k) = band := by
    apply Fin.ext
    change band.val - 1 + 1 = band.val
    omega
  have hfinal := radialTileFinalPerm_rowOne_last_nonfinalBand
    k hk previous hprevious
  have htarget : radialTileSpecialLeftTarget k hk
      previous.val = (band, (3, ⟨0, hk⟩)) := by
    simp only [radialTileSpecialLeftTarget, dite_eq_left hprevious]
    rw [hbandEq]
  rw [htarget] at hfinal
  rw [← hfinal, radialTileInReturn_at_finalPerm]
  let a : Fin (k - 1) := ⟨previous.val, by omega⟩
  have hpreviousEq :
      (⟨a.val, by have := a.isLt; omega⟩ : Fin k) = previous :=
    Fin.ext rfl
  have hside : radialTileSlotRedSide k hk
      (previous, (1, ⟨k - 1, by omega⟩)) = false := by
    have h := radialTileSlotRedSide_rowOne_nonfinalBand
      k hk a ⟨k - 1, by omega⟩
    simp only [hpreviousEq] at h
    simpa using h
  rw [hside, ite_eq_right (by decide)]

/-- The first band's row-three boundary port turns to its last
row-zero slot. -/
theorem radialTileInReturn_rowThree_zero_firstBand
    (k : ℕ) (hk : 0 < k) :
    radialTileInBlueReturnSlot k hk
      (⟨0, hk⟩, (3, ⟨0, hk⟩)) =
      (⟨0, hk⟩, (0, ⟨k - 1, by omega⟩)) := by
  rw [← radialTileFinalPerm_rowZero_last_firstBand k hk,
    radialTileInReturn_at_finalPerm,
    radialTileSlotRedSide_rowZero_firstBand,
    ite_eq_left rfl, radialTileRedMate_rowZero_firstBand]

/-- Every first-band row-zero slot returns to row two at the same
position, including position zero. -/
theorem radialTileInReturn_rowZero_firstBand
    (k : ℕ) (hk : 0 < k) (position : Fin k) :
    radialTileInBlueReturnSlot k hk
      (⟨0, hk⟩, (0, position)) =
      (⟨0, hk⟩, (2, position)) := by
  rw [← radialTileFinalPerm_rowTwo k hk ⟨0, hk⟩ position,
    radialTileInReturn_at_finalPerm]
  by_cases hzero : position.val = 0
  · have hposition : position = ⟨0, hk⟩ := Fin.ext hzero
    rw [hposition, radialTileSlotRedSide_rowTwo_zero,
      ite_eq_left rfl, radialTileRedMate_rowTwo_zero]
  · have hpositive : 0 < position.val := by omega
    let b : Fin (k - 1) := ⟨position.val - 1, by omega⟩
    have hposition :
        (⟨b.val + 1, by have := b.isLt; omega⟩ : Fin k) =
          position := by
      apply Fin.ext
      change position.val - 1 + 1 = position.val
      omega
    rw [← hposition,
      radialTileSlotRedSide_rowTwo_positive,
      ite_eq_right (by decide)]

/-- A positive row-two slot of the first band returns to the
preceding row-zero position. -/
theorem radialTileInReturn_rowTwo_firstBand_positive
    (k : ℕ) (hk : 0 < k)
    (position : Fin k) (hposition : 0 < position.val) :
    radialTileInBlueReturnSlot k hk
      (⟨0, hk⟩, (2, position)) =
      (⟨0, hk⟩, (0, ⟨position.val - 1, by omega⟩)) := by
  let previous : Fin k := ⟨position.val - 1, by omega⟩
  have hregular : previous.val + 1 < k := by
    dsimp [previous]
    have := position.isLt
    omega
  have hpositionEq :
      (⟨previous.val + 1, hregular⟩ : Fin k) =
        position := by
    apply Fin.ext
    change position.val - 1 + 1 = position.val
    omega
  have hfinal := radialTileFinalPerm_rowZero_regular
    k hk ⟨0, hk⟩ previous hregular
  rw [hpositionEq] at hfinal
  rw [← hfinal, radialTileInReturn_at_finalPerm,
    radialTileSlotRedSide_rowZero_firstBand,
    ite_eq_left rfl, radialTileRedMate_rowZero_firstBand]

end Undec.Core.Holant.Problem
