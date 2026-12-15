module

public import Undec.Core.Holant.Problem.PlanarPottsRadialRedSlotTables

/-!
# Four-cycle certificate for the outgoing radial return

The candidate all-width outgoing cycles have four slot positions,
with a separate seam pattern at the last position of each band. This
module proves their pointwise return equations before using them to
count cycles.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- Away from the last position, an outgoing return from row two
lands on row zero of the same band. -/
theorem radialTileOutReturn_rowTwo_regular
    (k : ℕ) (hk : 0 < k)
    (band position : Fin k)
    (hposition : position.val + 1 < k) :
    radialTileOutBlueReturnSlot k hk (band, (2, position)) =
      (band, (0, position)) := by
  rw [radialTileOutBlueReturnSlot_apply,
    radialTileFinalPerm_rowTwo]
  by_cases hband : band.val = 0
  · have hbandEq : band = ⟨0, hk⟩ := Fin.ext hband
    rw [hbandEq, radialTileSlotRedSide_rowZero_firstBand,
      ite_eq_left rfl]
  · have hpositive : 0 < band.val := by omega
    let a : Fin (k - 1) := ⟨band.val - 1, by omega⟩
    have hbandEq :
        (⟨a.val + 1, by have := a.isLt; omega⟩ : Fin k) =
          band := by
      apply Fin.ext
      dsimp [a]
      omega
    rw [← hbandEq,
      radialTileSlotRedSide_rowZero_laterBand]
    have hside : decide (position.val < k - 1) = true := by
      simp [show position.val < k - 1 by omega]
    rw [hside, ite_eq_left rfl]

/-- From a regular row-zero slot, the successor reaches the next
row-two slot, whose side-zero red mate is row three. -/
theorem radialTileOutReturn_rowZero_regular
    (k : ℕ) (hk : 0 < k)
    (band position : Fin k)
    (hposition : position.val + 1 < k) :
    radialTileOutBlueReturnSlot k hk (band, (0, position)) =
      (band, (3, ⟨position.val + 1, hposition⟩)) := by
  rw [radialTileOutBlueReturnSlot_apply,
    radialTileFinalPerm_rowZero_regular k hk band position hposition]
  let b : Fin (k - 1) := ⟨position.val, by omega⟩
  change (if radialTileSlotRedSide k hk
      (band, (2, ⟨b.val + 1, by have := b.isLt; omega⟩)) = true then
      (band, (2, ⟨b.val + 1, by have := b.isLt; omega⟩))
    else radialTileRedMate k hk
      (band, (2, ⟨b.val + 1, by have := b.isLt; omega⟩))) = _
  rw [radialTileSlotRedSide_rowTwo_positive,
    ite_eq_right (by decide), radialTileRedMate_rowTwo_positive]

/-- From a regular row-three slot the return reaches row one at the
preceding position. That row-one vertex has side one, including at
the final band's boundary. -/
theorem radialTileOutReturn_rowThree_regular
    (k : ℕ) (hk : 0 < k)
    (band : Fin k) (position : Fin (k - 1)) :
    radialTileOutBlueReturnSlot k hk
        (band, (3,
          ⟨position.val + 1, by have := position.isLt; omega⟩)) =
      (band, (1,
        ⟨position.val, by have := position.isLt; omega⟩)) := by
  have hpositive : 0 <
      (⟨position.val + 1,
        by have := position.isLt; omega⟩ : Fin k).val := by
    simp
  rw [radialTileOutBlueReturnSlot_apply,
    radialTileFinalPerm_rowThree_positive k hk band _ hpositive]
  have hposition :
      (⟨(position.val + 1) - 1, by omega⟩ : Fin k) =
        ⟨position.val, by have := position.isLt; omega⟩ :=
    Fin.ext (by change position.val + 1 - 1 = position.val; omega)
  rw [hposition]
  let b : Fin k :=
    ⟨position.val, by have := position.isLt; omega⟩
  change (if radialTileSlotRedSide k hk (band, (1, b)) = true
    then (band, (1, b))
    else radialTileRedMate k hk (band, (1, b))) = _
  by_cases hband : band.val + 1 < k
  · let a : Fin (k - 1) := ⟨band.val, by omega⟩
    have hbandEq :
        (⟨a.val, by have := a.isLt; omega⟩ : Fin k) = band :=
      Fin.ext rfl
    rw [← hbandEq,
      radialTileSlotRedSide_rowOne_nonfinalBand]
    have hside : decide (b.val < k - 1) = true := by
      simp [b, show position.val < k - 1 from position.isLt]
    rw [hside, ite_eq_left rfl]
  · have hlast : band.val = k - 1 := by
      have := band.isLt
      omega
    have hbandEq : band = ⟨k - 1, by omega⟩ :=
      Fin.ext hlast
    rw [hbandEq,
      radialTileSlotRedSide_rowOne_finalBand,
      ite_eq_left rfl]

/-- The final regular step returns from row one to the row-two
marker. At position zero it follows a boundary blue edge; elsewhere
it crosses the horizontal red mate. -/
theorem radialTileOutReturn_rowOne_regular
    (k : ℕ) (hk : 0 < k)
    (band position : Fin k)
    (hposition : position.val + 1 < k) :
    radialTileOutBlueReturnSlot k hk (band, (1, position)) =
      (band, (2, position)) := by
  rw [radialTileOutBlueReturnSlot_apply,
    radialTileFinalPerm_rowOne_regular k hk band position hposition]
  by_cases hzero : position.val = 0
  · have hpositionEq : position = ⟨0, hk⟩ := Fin.ext hzero
    rw [hpositionEq]
    rw [radialBandSlotNext_right_zero]
    rw [radialTileSlotRedSide_rowTwo_zero, ite_eq_left rfl]
  · have hpositive : 0 < position.val := by omega
    have hnext : radialBandSlotNext k hk (1, position) =
        (3, position) := by
      simp [radialBandSlotNext, hzero]
    rw [hnext]
    let b : Fin (k - 1) :=
      ⟨position.val - 1, by omega⟩
    have hpositionEq :
        (⟨b.val + 1, by have := b.isLt; omega⟩ : Fin k) =
          position := by
      apply Fin.ext
      dsimp [b]
      omega
    rw [← hpositionEq,
      radialTileSlotRedSide_rowThree_positive,
      ite_eq_right (by decide),
      radialTileRedMate_rowThree_positive]

theorem radialTileOutReturn_rowTwo_last_firstBand
    (k : ℕ) (hk : 0 < k) :
    radialTileOutBlueReturnSlot k hk
        (⟨0, hk⟩, (2, ⟨k - 1, by omega⟩)) =
      (⟨0, hk⟩, (0, ⟨k - 1, by omega⟩)) := by
  rw [radialTileOutBlueReturnSlot_apply,
    radialTileFinalPerm_rowTwo,
    radialTileSlotRedSide_rowZero_firstBand,
    ite_eq_left rfl]

theorem radialTileOutReturn_rowTwo_last_laterBand
    (k : ℕ) (hk : 0 < k)
    (band : Fin k) (hband : 0 < band.val) :
    radialTileOutBlueReturnSlot k hk
        (band, (2, ⟨k - 1, by omega⟩)) =
      (⟨band.val - 1, by omega⟩,
        (1, ⟨k - 1, by omega⟩)) := by
  rw [radialTileOutBlueReturnSlot_apply,
    radialTileFinalPerm_rowTwo]
  let a : Fin (k - 1) := ⟨band.val - 1, by omega⟩
  have hbandEq :
      (⟨a.val + 1, by have := a.isLt; omega⟩ : Fin k) =
        band := by
    apply Fin.ext
    dsimp [a]
    omega
  have hslotSide : radialTileSlotRedSide k hk
      (band, (0, ⟨k - 1, by omega⟩)) =
      decide (k - 1 < k - 1) := by
    simpa only [hbandEq] using
      radialTileSlotRedSide_rowZero_laterBand k hk a
        ⟨k - 1, by omega⟩
  have hslotMate : radialTileRedMate k hk
      (band, (0, ⟨k - 1, by omega⟩)) =
      (⟨a.val, by have := a.isLt; omega⟩,
        (1, ⟨k - 1, by omega⟩)) := by
    simpa only [hbandEq] using
      radialTileRedMate_rowZero_laterBand k hk a
        ⟨k - 1, by omega⟩
  have hside : decide (k - 1 < k - 1) = false := by simp
  rw [hslotSide, hside, ite_eq_right (by decide), hslotMate]

theorem radialTileOutReturn_rowZero_last_firstBand
    (k : ℕ) (hk : 0 < k) :
    radialTileOutBlueReturnSlot k hk
        (⟨0, hk⟩, (0, ⟨k - 1, by omega⟩)) =
      (⟨0, hk⟩, (3, ⟨0, hk⟩)) := by
  rw [radialTileOutBlueReturnSlot_apply,
    radialTileFinalPerm_rowZero_last_firstBand,
    radialTileSlotRedSide_rowThree_zero,
    ite_eq_left rfl]

theorem radialTileOutReturn_rowOne_last_nonfinalBand
    (k : ℕ) (hk : 0 < k)
    (band : Fin k) (hband : band.val + 1 < k) :
    radialTileOutBlueReturnSlot k hk
        (band, (1, ⟨k - 1, by omega⟩)) =
      (⟨band.val + 1, hband⟩, (3, ⟨0, hk⟩)) := by
  rw [radialTileOutBlueReturnSlot_apply,
    radialTileFinalPerm_rowOne_last_nonfinalBand k hk band hband]
  simp only [radialTileSpecialLeftTarget, dite_eq_left hband]
  rw [radialTileSlotRedSide_rowThree_zero, ite_eq_left rfl]

theorem radialTileOutReturn_rowThree_zero_nonfinalBand
    (k : ℕ) (hk : 0 < k)
    (band : Fin k) (hband : band.val + 1 < k) :
    radialTileOutBlueReturnSlot k hk
        (band, (3, ⟨0, hk⟩)) =
      (⟨band.val + 1, hband⟩,
        (0, ⟨k - 1, by omega⟩)) := by
  rw [radialTileOutBlueReturnSlot_apply,
    radialTileFinalPerm_rowThree_zero]
  let a : Fin (k - 1) := ⟨band.val, by omega⟩
  have hbandEq :
      (⟨a.val, by have := a.isLt; omega⟩ : Fin k) = band :=
    Fin.ext rfl
  have hslotSide : radialTileSlotRedSide k hk
      (band, (1, ⟨k - 1, by omega⟩)) = false := by
    have h := radialTileSlotRedSide_rowOne_nonfinalBand
      k hk a ⟨k - 1, by omega⟩
    rw [hbandEq] at h
    simpa using h
  have hslotMate : radialTileRedMate k hk
      (band, (1, ⟨k - 1, by omega⟩)) =
      (⟨band.val + 1, hband⟩,
        (0, ⟨k - 1, by omega⟩)) := by
    simpa only [hbandEq] using
      radialTileRedMate_rowOne_nonfinalBand k hk a
        ⟨k - 1, by omega⟩
  rw [hslotSide, ite_eq_right (by decide), hslotMate]

theorem radialTileOutReturn_rowThree_zero_finalBand
    (k : ℕ) (hk : 0 < k)
    (band : Fin k) (hband : band.val = k - 1) :
    radialTileOutBlueReturnSlot k hk
        (band, (3, ⟨0, hk⟩)) =
      (band, (1, ⟨k - 1, by omega⟩)) := by
  rw [radialTileOutBlueReturnSlot_apply,
    radialTileFinalPerm_rowThree_zero]
  have hbandEq : band = ⟨k - 1, by omega⟩ := Fin.ext hband
  have hside : radialTileSlotRedSide k hk
      (band, (1, ⟨k - 1, by omega⟩)) = true :=
    (congrArg (fun a : Fin k =>
      radialTileSlotRedSide k hk
        (a, (1, ⟨k - 1, by omega⟩))) hbandEq).trans
      (radialTileSlotRedSide_rowOne_finalBand k hk _)
  rw [hside, ite_eq_left rfl]

/-- A later band's last row-zero slot crosses the switch to the
previous band's last row-three slot, then its horizontal red mate
returns to row two. -/
theorem radialTileOutReturn_rowZero_last_laterBand
    (k : ℕ) (hk : 0 < k)
    (band : Fin k) (hband : 0 < band.val) :
    radialTileOutBlueReturnSlot k hk
        (band, (0, ⟨k - 1, by omega⟩)) =
      (⟨band.val - 1, by omega⟩,
        (2, ⟨k - 1, by omega⟩)) := by
  rw [radialTileOutBlueReturnSlot_apply,
    radialTileFinalPerm_rowZero_last_laterBand k hk band hband]
  have hj : band.val - 1 + 1 < k := by
    have := band.isLt
    omega
  simp only [radialTileSpecialRightTarget, dite_eq_left hj]
  let b : Fin (k - 1) := ⟨k - 2, by omega⟩
  have hlast :
      (⟨b.val + 1, by have := b.isLt; omega⟩ : Fin k) =
        ⟨k - 1, by omega⟩ := by
    apply Fin.ext
    dsimp [b]
    omega
  rw [← hlast,
    radialTileSlotRedSide_rowThree_positive,
    ite_eq_right (by decide),
    radialTileRedMate_rowThree_positive]

/-- In the final band, the last row-one slot closes the seam cycle.
At width one its blue successor is directly row two; at larger
widths the last horizontal red mate gives the same result. -/
theorem radialTileOutReturn_rowOne_last_finalBand
    (k : ℕ) (hk : 0 < k)
    (band : Fin k) (hband : band.val = k - 1) :
    radialTileOutBlueReturnSlot k hk
        (band, (1, ⟨k - 1, by omega⟩)) =
      (band, (2, ⟨k - 1, by omega⟩)) := by
  rw [radialTileOutBlueReturnSlot_apply,
    radialTileFinalPerm_rowOne_last_finalBand k hk band hband,
    radialTileSlotNextPerm_apply]
  by_cases hone : k = 1
  · subst k
    have hpos : (⟨1 - 1, by omega⟩ : Fin 1) =
        ⟨0, by omega⟩ := by
      apply Fin.ext
      omega
    rw [hpos, radialBandSlotNext_right_zero,
      radialTileSlotRedSide_rowTwo_zero, ite_eq_left rfl]
  · have hkbig : 1 < k := by omega
    have hlastPositive : 0 <
        (⟨k - 1, by omega⟩ : Fin k).val := by
      simp
      omega
    rw [radialBandSlotNext_right_step k hk
      ⟨k - 1, by omega⟩ hlastPositive]
    let b : Fin (k - 1) := ⟨k - 2, by omega⟩
    have hlast :
        (⟨b.val + 1, by have := b.isLt; omega⟩ : Fin k) =
          ⟨k - 1, by omega⟩ := by
      apply Fin.ext
      dsimp [b]
      omega
    rw [← hlast,
      radialTileSlotRedSide_rowThree_positive,
      ite_eq_right (by decide),
      radialTileRedMate_rowThree_positive]

end Undec.Core.Holant.Problem
