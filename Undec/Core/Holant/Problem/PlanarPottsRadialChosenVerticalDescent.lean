module

public import Undec.Core.Holant.Problem.PlanarPottsRadialChosenPathClass

/-!
# Local descent steps for the vertical selected radial phase

The following equations expose concrete selected edges in slot
coordinates. They support an induction showing that each slot
reaches one boundary port in its diagonal class.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

theorem radialTileRedSlotPairing_rowZero_positiveBand
    (k : ℕ) (hk : 0 < k) (band position : Fin k)
    (hband : 0 < band.val) :
    radialTileRedSlotPairing k hk (band, (0, position)) =
      (⟨band.val - 1, by omega⟩, (1, position)) := by
  let a : Fin (k - 1) := ⟨band.val - 1, by omega⟩
  have hslot : (band, (0, position)) =
      radialRedSiteNortheastSlot (.inl (a, position)) := by
    apply Prod.ext
    · apply Fin.ext
      change band.val = band.val - 1 + 1
      omega
    · rfl
  rw [hslot, radialTileRedSlotPairing_northeast]
  rfl

theorem radialTileRedSlotPairing_rowThree_positivePosition
    (k : ℕ) (hk : 0 < k) (band position : Fin k)
    (hposition : 0 < position.val) :
    radialTileRedSlotPairing k hk (band, (3, position)) =
      (band, (2, position)) := by
  let p : Fin (k - 1) := ⟨position.val - 1, by omega⟩
  have hslot : (band, (3, position)) =
      radialRedSiteNortheastSlot (.inr (band, p)) := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · apply Fin.ext
        change position.val = position.val - 1 + 1
        omega
  rw [hslot, radialTileRedSlotPairing_northeast]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · apply Fin.ext
      change position.val - 1 + 1 = position.val
      omega

theorem radialTileChosenVertical_rowZero_regular
    (k : ℕ) (hk : 0 < k) (band position : Fin k)
    (hregular : position.val + 1 < k) :
    radialTileChosenBlueMate k hk true (band, (0, position)) =
      (band, (2, ⟨position.val + 1, hregular⟩)) := by
  simpa [radialTileChosenBlueMate, radialTileBlueVertical] using
    radialTileFinalPerm_rowZero_regular k hk band position hregular

theorem radialTileChosenVertical_rowOne_regular_positive
    (k : ℕ) (hk : 0 < k) (band position : Fin k)
    (hpositive : 0 < position.val)
    (hregular : position.val + 1 < k) :
    radialTileChosenBlueMate k hk true (band, (1, position)) =
      (band, (3, position)) := by
  rw [radialTileChosenBlueMate, ite_eq_left (by rfl)]
  rw [radialTileFinalPerm_rowOne_regular k hk band position hregular]
  simp [radialBandSlotNext, Nat.ne_of_gt hpositive]

theorem radialTileChosenVertical_rowOne_regular_zero
    (k : ℕ) (hk : 0 < k) (band : Fin k)
    (hklarge : 1 < k) :
    radialTileChosenBlueMate k hk true
        (band, (1, ⟨0, hk⟩)) =
      (band, (2, ⟨0, hk⟩)) := by
  rw [radialTileChosenBlueMate, ite_eq_left (by rfl)]
  rw [radialTileFinalPerm_rowOne_regular
    k hk band ⟨0, hk⟩ (by omega)]
  simp [radialBandSlotNext]

theorem radialTileChosenVertical_rowOne_last_nonfinal
    (k : ℕ) (hk : 0 < k) (band : Fin k)
    (hband : band.val + 1 < k) :
    radialTileChosenBlueMate k hk true
        (band, (1, ⟨k - 1, by omega⟩)) =
      (⟨band.val + 1, hband⟩, (3, ⟨0, hk⟩)) := by
  rw [radialTileChosenBlueMate, ite_eq_left (by rfl)]
  rw [radialTileFinalPerm_rowOne_last_nonfinalBand
    k hk band hband]
  simp [radialTileSpecialLeftTarget, hband]

theorem radialTileChosenVertical_rowOne_last_final
    (k : ℕ) (hk : 0 < k) (band : Fin k)
    (hband : band.val = k - 1) (hklarge : 1 < k) :
    radialTileChosenBlueMate k hk true
        (band, (1, ⟨k - 1, by omega⟩)) =
      (band, (3, ⟨k - 1, by omega⟩)) := by
  rw [radialTileChosenBlueMate, ite_eq_left (by rfl)]
  rw [radialTileFinalPerm_rowOne_last_finalBand
    k hk band hband]
  simp [radialTileSlotNextPerm_apply, radialBandSlotNext,
    show k - 1 ≠ 0 by omega]

theorem radialTileChosenVertical_rowTwo_positivePosition
    (k : ℕ) (hk : 0 < k) (band position : Fin k)
    (hposition : 0 < position.val) :
    radialTileChosenBlueMate k hk true (band, (2, position)) =
      (band, (0, ⟨position.val - 1, by omega⟩)) := by
  let prior : Fin k := ⟨position.val - 1, by omega⟩
  have hprior : prior.val + 1 < k := by
    dsimp [prior]
    have := position.isLt
    omega
  have hblue := radialTileChosenVertical_rowZero_regular
    k hk band prior hprior
  have htarget : ((band, (2, ⟨prior.val + 1, hprior⟩)) :
      RadialTileSlot k) = (band, (2, position)) := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · apply Fin.ext
        change position.val - 1 + 1 = position.val
        omega
  have hblue' : radialTileChosenBlueMate k hk true
      (band, (0, prior)) = (band, (2, position)) :=
    hblue.trans htarget
  have hreturn := radialTileChosenBlueMate_involutive
    k hk true (band, (0, prior))
  rw [hblue'] at hreturn
  exact hreturn

end Undec.Core.Holant.Problem
