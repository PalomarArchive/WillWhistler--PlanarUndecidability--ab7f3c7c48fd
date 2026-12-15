module

public import Undec.Core.Holant.Problem.PlanarPottsRadialChosenVerticalDescent

/-!
# Local descent steps for the horizontal selected radial phase

The horizontal chosen blue edge follows the final successor from
rows two and three. Inverting those steps gives the corresponding
row-zero and row-one equations.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

theorem radialTileChosenHorizontal_rowTwo
    (k : ℕ) (hk : 0 < k) (band position : Fin k) :
    radialTileChosenBlueMate k hk false (band, (2, position)) =
      (band, (0, position)) := by
  simpa [radialTileChosenBlueMate, radialTileBlueVertical] using
    radialTileFinalPerm_rowTwo k hk band position

theorem radialTileChosenHorizontal_rowZero
    (k : ℕ) (hk : 0 < k) (band position : Fin k) :
    radialTileChosenBlueMate k hk false (band, (0, position)) =
      (band, (2, position)) := by
  have hblue := radialTileChosenHorizontal_rowTwo k hk band position
  have hreturn := radialTileChosenBlueMate_involutive
    k hk false (band, (2, position))
  rw [hblue] at hreturn
  exact hreturn

theorem radialTileChosenHorizontal_rowThree_positive
    (k : ℕ) (hk : 0 < k) (band position : Fin k)
    (hposition : 0 < position.val) :
    radialTileChosenBlueMate k hk false (band, (3, position)) =
      (band, (1, ⟨position.val - 1, by omega⟩)) := by
  simpa [radialTileChosenBlueMate, radialTileBlueVertical] using
    radialTileFinalPerm_rowThree_positive k hk band position hposition

theorem radialTileChosenHorizontal_rowThree_zero
    (k : ℕ) (hk : 0 < k) (band : Fin k) :
    radialTileChosenBlueMate k hk false (band, (3, ⟨0, hk⟩)) =
      (band, (1, ⟨k - 1, by omega⟩)) := by
  simpa [radialTileChosenBlueMate, radialTileBlueVertical] using
    radialTileFinalPerm_rowThree_zero k hk band

theorem radialTileChosenHorizontal_rowOne_regular
    (k : ℕ) (hk : 0 < k) (band position : Fin k)
    (hregular : position.val + 1 < k) :
    radialTileChosenBlueMate k hk false (band, (1, position)) =
      (band, (3, ⟨position.val + 1, hregular⟩)) := by
  let next : Fin k := ⟨position.val + 1, hregular⟩
  have hpositive : 0 < next.val := by simp [next]
  have hblue := radialTileChosenHorizontal_rowThree_positive
    k hk band next hpositive
  have htarget : ((band, (1, ⟨next.val - 1, by omega⟩)) :
      RadialTileSlot k) = (band, (1, position)) := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · apply Fin.ext
        change position.val + 1 - 1 = position.val
        omega
  have hblue' : radialTileChosenBlueMate k hk false
      (band, (3, next)) = (band, (1, position)) :=
    hblue.trans htarget
  have hreturn := radialTileChosenBlueMate_involutive
    k hk false (band, (3, next))
  rw [hblue'] at hreturn
  exact hreturn

theorem radialTileChosenHorizontal_rowOne_last
    (k : ℕ) (hk : 0 < k) (band : Fin k) :
    radialTileChosenBlueMate k hk false
        (band, (1, ⟨k - 1, by omega⟩)) =
      (band, (3, ⟨0, hk⟩)) := by
  have hblue := radialTileChosenHorizontal_rowThree_zero k hk band
  have hreturn := radialTileChosenBlueMate_involutive
    k hk false (band, (3, ⟨0, hk⟩))
  rw [hblue] at hreturn
  exact hreturn

end Undec.Core.Holant.Problem
