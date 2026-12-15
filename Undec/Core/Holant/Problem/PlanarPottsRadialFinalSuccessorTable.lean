module

public import Undec.Core.Holant.Problem.PlanarPottsRadialTypedFaceOrbitBridge

/-!
# Pointwise blue successor away from the radial seam

The final blue successor differs from the cyclic successor inside
each band only at the two last-position predecessors of each band
switch. These equations are the input for an exact all-width account
of the blue first-return cycles.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- A slot outside every switched predecessor keeps its unswitched
band successor. -/
theorem radialTileFinalPerm_other
    (k : ℕ) (hk : 0 < k) (slot : RadialTileSlot k)
    (hother : ∀ j : ℕ, (hj : j + 1 < k) →
      slot ≠ radialTileSpecialRightSlot k j hj ∧
      slot ≠ radialTileSpecialLeftSlot k j hj) :
    radialTileFinalPerm k hk slot =
      radialTileSlotNextPerm k hk slot := by
  unfold radialTileFinalPerm
  apply radialTilePrefix_avoids_initial k hk (k - 1)
    (by omega) slot
  intro j hj hvalid
  exact hother j hvalid

/-- No slot in row two or three is a switched predecessor. -/
theorem radialTileFinalPerm_lowerRow
    (k : ℕ) (hk : 0 < k)
    (band position : Fin k) (row : Fin 4)
    (hrow : row.val = 2 ∨ row.val = 3) :
    radialTileFinalPerm k hk (band, (row, position)) =
      radialTileSlotNextPerm k hk (band, (row, position)) := by
  apply radialTileFinalPerm_other
  intro j hj
  constructor
  · intro heq
    have h := congrArg (fun slot : RadialTileSlot k =>
      slot.2.1.val) heq
    simp [radialTileSpecialRightSlot] at h
    omega
  · intro heq
    have h := congrArg (fun slot : RadialTileSlot k =>
      slot.2.1.val) heq
    simp [radialTileSpecialLeftSlot] at h
    omega

/-- A row-zero slot before the last position is untouched by every
band switch. -/
theorem radialTileFinalPerm_rowZero_regular
    (k : ℕ) (hk : 0 < k)
    (band position : Fin k)
    (hposition : position.val + 1 < k) :
    radialTileFinalPerm k hk (band, (0, position)) =
      (band, (2, ⟨position.val + 1, hposition⟩)) := by
  rw [radialTileFinalPerm_other]
  · simp [radialTileSlotNextPerm_apply,
      radialBandSlotNext, hposition]
  · intro j hj
    constructor
    · intro heq
      have h := congrArg (fun slot : RadialTileSlot k =>
        slot.2.1.val) heq
      simp [radialTileSpecialRightSlot] at h
    · intro heq
      have h := congrArg (fun slot : RadialTileSlot k =>
        slot.2.2.val) heq
      simp [radialTileSpecialLeftSlot] at h
      omega

/-- A row-one slot before the last position is likewise untouched. -/
theorem radialTileFinalPerm_rowOne_regular
    (k : ℕ) (hk : 0 < k)
    (band position : Fin k)
    (hposition : position.val + 1 < k) :
    radialTileFinalPerm k hk (band, (1, position)) =
      (band, radialBandSlotNext k hk (1, position)) := by
  rw [radialTileFinalPerm_other]
  · rfl
  · intro j hj
    constructor
    · intro heq
      have h := congrArg (fun slot : RadialTileSlot k =>
        slot.2.2.val) heq
      simp [radialTileSpecialRightSlot] at h
      omega
    · intro heq
      have h := congrArg (fun slot : RadialTileSlot k =>
        slot.2.1.val) heq
      simp [radialTileSpecialLeftSlot] at h

theorem radialTileFinalPerm_rowTwo
    (k : ℕ) (hk : 0 < k)
    (band position : Fin k) :
    radialTileFinalPerm k hk (band, (2, position)) =
      (band, (0, position)) := by
  rw [radialTileFinalPerm_lowerRow k hk band position 2
    (Or.inl rfl)]
  simp [radialTileSlotNextPerm_apply, radialBandSlotNext]

theorem radialTileFinalPerm_rowThree_zero
    (k : ℕ) (hk : 0 < k) (band : Fin k) :
    radialTileFinalPerm k hk (band, (3, ⟨0, hk⟩)) =
      (band, (1, ⟨k - 1, by omega⟩)) := by
  rw [radialTileFinalPerm_lowerRow k hk band ⟨0, hk⟩ 3
    (Or.inr rfl)]
  simp [radialTileSlotNextPerm_apply, radialBandSlotNext]

theorem radialTileFinalPerm_rowThree_positive
    (k : ℕ) (hk : 0 < k)
    (band position : Fin k) (hposition : 0 < position.val) :
    radialTileFinalPerm k hk (band, (3, position)) =
      (band, (1, ⟨position.val - 1, by omega⟩)) := by
  rw [radialTileFinalPerm_lowerRow k hk band position 3
    (Or.inr rfl)]
  simp [radialTileSlotNextPerm_apply, radialBandSlotNext,
    Nat.ne_of_gt hposition]

/-- At the first band's last row-zero slot there is no preceding
band switch. -/
theorem radialTileFinalPerm_rowZero_last_firstBand
    (k : ℕ) (hk : 0 < k) :
    radialTileFinalPerm k hk
        (⟨0, hk⟩, (0, ⟨k - 1, by omega⟩)) =
      (⟨0, hk⟩, (3, ⟨0, hk⟩)) := by
  rw [radialTileFinalPerm_other]
  · simp [radialTileSlotNextPerm_apply,
      radialBandSlotNext, show ¬k - 1 + 1 < k by omega]
  · intro j hj
    constructor
    · intro heq
      have h := congrArg (fun slot : RadialTileSlot k =>
        slot.2.1.val) heq
      simp [radialTileSpecialRightSlot] at h
    · intro heq
      have h := congrArg (fun slot : RadialTileSlot k =>
        slot.1.val) heq
      simp [radialTileSpecialLeftSlot] at h

/-- Every later band's last row-zero slot is the left predecessor of
its preceding switch. -/
theorem radialTileFinalPerm_rowZero_last_laterBand
    (k : ℕ) (hk : 0 < k)
    (band : Fin k) (hband : 0 < band.val) :
    radialTileFinalPerm k hk
        (band, (0, ⟨k - 1, by omega⟩)) =
      radialTileSpecialRightTarget k hk (band.val - 1) := by
  let j := band.val - 1
  have hj : j + 1 < k := by
    dsimp [j]
    omega
  have hslot :
      (band, (0, ⟨k - 1, by omega⟩)) =
        radialTileSpecialLeftSlot k j hj := by
    apply Prod.ext
    · apply Fin.ext
      dsimp [j, radialTileSpecialLeftSlot]
      omega
    · rfl
  rw [hslot]
  exact radialTileSwitchPrefix_left k hk (k - 1) j
    (by omega) (by omega) hj

/-- A nonfinal band's last row-one slot is the right predecessor of
its following switch. -/
theorem radialTileFinalPerm_rowOne_last_nonfinalBand
    (k : ℕ) (hk : 0 < k)
    (band : Fin k) (hband : band.val + 1 < k) :
    radialTileFinalPerm k hk
        (band, (1, ⟨k - 1, by omega⟩)) =
      radialTileSpecialLeftTarget k hk band.val := by
  have hslot :
      (band, (1, ⟨k - 1, by omega⟩)) =
        radialTileSpecialRightSlot k band.val hband := by
    apply Prod.ext
    · apply Fin.ext
      rfl
    · rfl
  rw [hslot]
  exact radialTileSwitchPrefix_right k hk (k - 1)
    band.val (by omega) (by omega) hband

theorem radialTileFinalPerm_rowOne_last_finalBand
    (k : ℕ) (hk : 0 < k)
    (band : Fin k) (hband : band.val = k - 1) :
    radialTileFinalPerm k hk
        (band, (1, ⟨k - 1, by omega⟩)) =
      radialTileSlotNextPerm k hk
        (band, (1, ⟨k - 1, by omega⟩)) := by
  apply radialTileFinalPerm_other
  intro j hj
  constructor
  · intro heq
    have h := congrArg (fun slot : RadialTileSlot k =>
      slot.1.val) heq
    simp [radialTileSpecialRightSlot] at h
    omega
  · intro heq
    have h := congrArg (fun slot : RadialTileSlot k =>
      slot.2.1.val) heq
    simp [radialTileSpecialLeftSlot] at h

end Undec.Core.Holant.Problem
