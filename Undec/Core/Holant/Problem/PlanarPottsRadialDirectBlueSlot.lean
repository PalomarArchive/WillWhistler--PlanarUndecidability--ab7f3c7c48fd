module

public import Undec.Core.Holant.Problem.PlanarPottsRadialInOuterReturn
public import Undec.Core.Holant.Problem.PlanarPottsRadialBlueMapCode
public import Mathlib.Tactic

/-!
# Direct blue successor on the numbered radial slot carrier

The four row cases include the two seam switches explicitly. The
formulas use only band, row, position, comparisons, addition and
subtraction. They agree pointwise with the final switched permutation.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- Direct successor on the three-coordinate slot carrier. -/
def radialTileDirectBlueNext (k : ℕ) (hk : 0 < k) :
    RadialTileSlot k → RadialTileSlot k
  | (band, (row, position)) =>
      if hrowZero : row.val = 0 then
        if hregular : position.val + 1 < k then
          (band, (2, ⟨position.val + 1, hregular⟩))
        else if hfirst : band.val = 0 then
          (band, (3, ⟨0, hk⟩))
        else
          (⟨band.val - 1, by omega⟩,
            (3, ⟨k - 1, by omega⟩))
      else if hrowOne : row.val = 1 then
        if hseam : position.val + 1 = k ∧ band.val + 1 < k then
          (⟨band.val + 1, hseam.2⟩, (3, ⟨0, hk⟩))
        else if hzero : position.val = 0 then
          (band, (2, ⟨0, hk⟩))
        else
          (band, (3, position))
      else if hrowTwo : row.val = 2 then
        (band, (0, position))
      else if hzero : position.val = 0 then
        (band, (1, ⟨k - 1, by omega⟩))
      else
        (band, (1, ⟨position.val - 1, by omega⟩))

/-- The direct successor is the proved all-width seam-switched successor. -/
theorem radialTileDirectBlueNext_eq_finalPerm
    (k : ℕ) (hk : 0 < k) (slot : RadialTileSlot k) :
    radialTileDirectBlueNext k hk slot =
      radialTileFinalPerm k hk slot := by
  rcases slot with ⟨band, row, position⟩
  fin_cases row
  · by_cases hregular : position.val + 1 < k
    · simpa [radialTileDirectBlueNext, hregular] using
        (radialTileFinalPerm_rowZero_regular k hk band position hregular).symm
    · have hlast : position.val = k - 1 := by omega
      have hposition : position = ⟨k - 1, by omega⟩ := Fin.ext hlast
      rw [hposition]
      have hnotRegular : ¬ k - 1 + 1 < k := by omega
      by_cases hfirst : band.val = 0
      · have hband : band = ⟨0, hk⟩ := Fin.ext hfirst
        rw [hband]
        simpa [radialTileDirectBlueNext, hnotRegular] using
          (radialTileFinalPerm_rowZero_last_firstBand k hk).symm
      · have hpositive : 0 < band.val := by omega
        have h := radialTileFinalPerm_rowZero_last_laterBand
          k hk band hpositive
        simpa [radialTileDirectBlueNext, hnotRegular, hfirst,
          radialTileSpecialRightTarget,
          show band.val - 1 + 1 < k by omega] using h.symm
  · by_cases hseam : position.val + 1 = k ∧ band.val + 1 < k
    · have hlast : position.val = k - 1 := by omega
      have hposition : position = ⟨k - 1, by omega⟩ :=
        Fin.ext hlast
      rw [hposition]
      have hlastEq : k - 1 + 1 = k := by omega
      have h := radialTileFinalPerm_rowOne_last_nonfinalBand
        k hk band hseam.2
      simpa [radialTileDirectBlueNext, hlastEq, hseam.2,
        radialTileSpecialLeftTarget] using h.symm
    · by_cases hzero : position.val = 0
      · have hposition : position = ⟨0, hk⟩ := Fin.ext hzero
        rw [hposition]
        have hnotSeam : ¬(1 = k ∧ band.val + 1 < k) := by omega
        simpa [radialTileDirectBlueNext, hnotSeam] using
          (radialTileFinalPerm_rowOne_zero k hk band).symm
      · by_cases hregular : position.val + 1 < k
        · have h := radialTileFinalPerm_rowOne_regular
            k hk band position hregular
          simpa [radialTileDirectBlueNext, hseam, hzero,
            radialBandSlotNext] using h.symm
        · have hlast : position.val = k - 1 := by omega
          have hposition : position = ⟨k - 1, by omega⟩ :=
            Fin.ext hlast
          rw [hposition]
          have hlastEq : k - 1 + 1 = k := by omega
          have hband : band.val = k - 1 := by omega
          have hnotBand : ¬ band.val + 1 < k := by omega
          have hnotZero : k - 1 ≠ 0 := by omega
          have h := radialTileFinalPerm_rowOne_last_finalBand
            k hk band hband
          simpa [radialTileDirectBlueNext, hlastEq, hnotBand, hnotZero,
            radialTileSlotNextPerm_apply, radialBandSlotNext]
            using h.symm
  · simpa [radialTileDirectBlueNext] using
      (radialTileFinalPerm_rowTwo k hk band position).symm
  · by_cases hzero : position.val = 0
    · have hposition : position = ⟨0, hk⟩ := Fin.ext hzero
      rw [hposition]
      simpa [radialTileDirectBlueNext] using
        (radialTileFinalPerm_rowThree_zero k hk band).symm
    · simpa [radialTileDirectBlueNext, hzero] using
        (radialTileFinalPerm_rowThree_positive
          k hk band position (by omega)).symm

/-- Direct predecessor on the three-coordinate slot carrier. -/
def radialTileDirectBluePrev (k : ℕ) (hk : 0 < k) :
    RadialTileSlot k → RadialTileSlot k
  | (band, (row, position)) =>
      if hrowZero : row.val = 0 then
        (band, (2, position))
      else if hrowOne : row.val = 1 then
        if hlast : position.val + 1 = k then
          (band, (3, ⟨0, hk⟩))
        else
          (band, (3, ⟨position.val + 1, by omega⟩))
      else if hrowTwo : row.val = 2 then
        if hzero : position.val = 0 then
          (band, (1, ⟨0, hk⟩))
        else
          (band, (0, ⟨position.val - 1, by omega⟩))
      else if hzero : position.val = 0 then
        if hfirst : band.val = 0 then
          (band, (0, ⟨k - 1, by omega⟩))
        else
          (⟨band.val - 1, by omega⟩,
            (1, ⟨k - 1, by omega⟩))
      else if hseam : position.val + 1 = k ∧ band.val + 1 < k then
        (⟨band.val + 1, hseam.2⟩,
          (0, ⟨k - 1, by omega⟩))
      else
        (band, (1, position))

/-- The direct predecessor is a left inverse of the direct successor. -/
theorem radialTileDirectBlueNext_prev
    (k : ℕ) (hk : 0 < k) (slot : RadialTileSlot k) :
    radialTileDirectBlueNext k hk
      (radialTileDirectBluePrev k hk slot) = slot := by
  rcases slot with ⟨band, row, position⟩
  fin_cases row <;>
    simp [radialTileDirectBlueNext, radialTileDirectBluePrev] <;>
    split_ifs <;>
    simp_all [Fin.ext_iff] <;>
    (try dsimp at *) <;>
    omega

/-- The direct predecessor equals the inverse of the final permutation. -/
theorem radialTileDirectBluePrev_eq_finalPerm_symm
    (k : ℕ) (hk : 0 < k) (slot : RadialTileSlot k) :
    radialTileDirectBluePrev k hk slot =
      (radialTileFinalPerm k hk).symm slot := by
  apply (radialTileFinalPerm k hk).injective
  rw [← radialTileDirectBlueNext_eq_finalPerm k hk,
    radialTileDirectBlueNext_prev]
  simp

/-- Numeric product layout for one blue slot. -/
def radialBlueSlotNumber (k band row position : ℕ) : ℕ :=
  4 * k * band + k * row + position

/-- Direct arithmetic successor on a numeric blue slot. -/
def radialBlueSlotNextNumber (k index : ℕ) : ℕ :=
  let band := index / (4 * k)
  let within := index % (4 * k)
  let row := within / k
  let position := within % k
  if row = 0 then
    if position + 1 < k then
      radialBlueSlotNumber k band 2 (position + 1)
    else if band = 0 then
      radialBlueSlotNumber k band 3 0
    else
      radialBlueSlotNumber k (band - 1) 3 (k - 1)
  else if row = 1 then
    if position + 1 = k ∧ band + 1 < k then
      radialBlueSlotNumber k (band + 1) 3 0
    else if position = 0 then
      radialBlueSlotNumber k band 2 0
    else
      radialBlueSlotNumber k band 3 position
  else if row = 2 then
    radialBlueSlotNumber k band 0 position
  else if position = 0 then
    radialBlueSlotNumber k band 1 (k - 1)
  else
    radialBlueSlotNumber k band 1 (position - 1)

/-- Direct arithmetic predecessor on a numeric blue slot. -/
def radialBlueSlotPrevNumber (k index : ℕ) : ℕ :=
  let band := index / (4 * k)
  let within := index % (4 * k)
  let row := within / k
  let position := within % k
  if row = 0 then
    radialBlueSlotNumber k band 2 position
  else if row = 1 then
    radialBlueSlotNumber k band 3
      (if position + 1 = k then 0 else position + 1)
  else if row = 2 then
    if position = 0 then
      radialBlueSlotNumber k band 1 0
    else
      radialBlueSlotNumber k band 0 (position - 1)
  else if position = 0 then
    if band = 0 then
      radialBlueSlotNumber k band 0 (k - 1)
    else
      radialBlueSlotNumber k (band - 1) 1 (k - 1)
  else if position + 1 = k ∧ band + 1 < k then
    radialBlueSlotNumber k (band + 1) 0 (k - 1)
  else
    radialBlueSlotNumber k band 1 position

/-- The tile's `Fin` numbering has the same arithmetic layout. -/
theorem radialTileSlotIndexEquiv_val
    (k : ℕ) (slot : RadialTileSlot k) :
    (radialTileSlotIndexEquiv k slot).val =
      radialBlueSlotNumber k slot.1.val slot.2.1.val slot.2.2.val := by
  rcases slot with ⟨band, row, position⟩
  simp [radialTileSlotIndexEquiv, radialBlueSlotNumber,
    finProdFinEquiv]
  ring

/-- Arithmetic quotient and remainder recover the typed band, row and
position from a valid slot number. -/
theorem radialTileSlotIndexEquiv_decode
    (k : ℕ) (hk : 0 < k) (slot : RadialTileSlot k) :
    let index := (radialTileSlotIndexEquiv k slot).val
    index / (4 * k) = slot.1.val ∧
      (index % (4 * k)) / k = slot.2.1.val ∧
      (index % (4 * k)) % k = slot.2.2.val := by
  rcases slot with ⟨band, row, position⟩
  rw [radialTileSlotIndexEquiv_val]
  change (radialBlueSlotNumber k band.val row.val position.val /
      (4 * k) = band.val) ∧
    (radialBlueSlotNumber k band.val row.val position.val %
      (4 * k) / k = row.val) ∧
    (radialBlueSlotNumber k band.val row.val position.val %
      (4 * k) % k = position.val)
  have hrow : row.val ≤ 3 := by omega
  have hrowMul : k * row.val ≤ 3 * k := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left k hrow
  have hwithin : k * row.val + position.val < 4 * k := by
    omega
  have hpos : position.val < k := position.isLt
  have hnumber :
      radialBlueSlotNumber k band.val row.val position.val =
        (4 * k) * band.val +
          (k * row.val + position.val) := by
    unfold radialBlueSlotNumber
    ring
  rw [hnumber]
  have hdiv :
      ((4 * k) * band.val +
        (k * row.val + position.val)) / (4 * k) =
          band.val := by
    rw [Nat.mul_add_div (by omega)]
    simp [Nat.div_eq_of_lt hwithin]
  have hmod :
      ((4 * k) * band.val +
        (k * row.val + position.val)) % (4 * k) =
          k * row.val + position.val := by
    rw [Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hwithin
  rw [hdiv, hmod]
  constructor
  · rfl
  constructor
  · rw [Nat.mul_add_div hk]
    simp [Nat.div_eq_of_lt hpos]
  · rw [Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hpos

/-- The arithmetic successor formula agrees with the typed direct table
under the `Fin` product numbering. -/
theorem radialBlueSlotNextNumber_typed
    (k : ℕ) (hk : 0 < k) (slot : RadialTileSlot k) :
    radialBlueSlotNextNumber k
        (radialTileSlotIndexEquiv k slot).val =
      (radialTileSlotIndexEquiv k
        (radialTileDirectBlueNext k hk slot)).val := by
  rcases slot with ⟨band, row, position⟩
  obtain ⟨hband, hrow, hposition⟩ :=
    radialTileSlotIndexEquiv_decode k hk (band, (row, position))
  unfold radialBlueSlotNextNumber
  simp only [hband, hrow, hposition]
  fin_cases row <;>
    simp [radialTileDirectBlueNext,
      radialTileSlotIndexEquiv_val,
      radialBlueSlotNumber] <;>
    split_ifs <;>
    simp_all

/-- The arithmetic predecessor formula agrees with the typed direct
inverse table under the same numbering. -/
theorem radialBlueSlotPrevNumber_typed
    (k : ℕ) (hk : 0 < k) (slot : RadialTileSlot k) :
    radialBlueSlotPrevNumber k
        (radialTileSlotIndexEquiv k slot).val =
      (radialTileSlotIndexEquiv k
        (radialTileDirectBluePrev k hk slot)).val := by
  rcases slot with ⟨band, row, position⟩
  obtain ⟨hband, hrow, hposition⟩ :=
    radialTileSlotIndexEquiv_decode k hk (band, (row, position))
  unfold radialBlueSlotPrevNumber
  simp only [hband, hrow, hposition]
  fin_cases row <;>
    simp [radialTileDirectBluePrev,
      radialTileSlotIndexEquiv_val,
      radialBlueSlotNumber] <;>
    split_ifs <;>
    simp_all

/-- The numeric successor is the final blue permutation at every valid
arithmetic slot index. -/
theorem radialBlueSlotNextNumber_finalPerm
    (k : ℕ) (hk : 0 < k)
    (index : Fin (k * (4 * k))) :
    radialBlueSlotNextNumber k index.val =
      (radialTileIndexedPerm k hk index).val := by
  obtain ⟨slot, rfl⟩ :=
    (radialTileSlotIndexEquiv k).surjective index
  rw [radialBlueSlotNextNumber_typed,
    radialTileDirectBlueNext_eq_finalPerm,
    radialTileIndexedPerm_intertwines]

/-- The numeric predecessor is the inverse final blue permutation at
every valid arithmetic slot index. -/
theorem radialBlueSlotPrevNumber_finalPerm
    (k : ℕ) (hk : 0 < k)
    (index : Fin (k * (4 * k))) :
    radialBlueSlotPrevNumber k index.val =
      ((radialTileIndexedPerm k hk).symm index).val := by
  obtain ⟨slot, rfl⟩ :=
    (radialTileSlotIndexEquiv k).surjective index
  rw [radialBlueSlotPrevNumber_typed k hk slot,
    radialTileDirectBluePrev_eq_finalPerm_symm k hk slot]
  simp [radialTileIndexedPerm]

/-- Both direct arithmetic functions stay within the valid slot range. -/
theorem radialBlueSlotNumbers_lt
    (k : ℕ) (hk : 0 < k)
    (index : Fin (k * (4 * k))) :
    radialBlueSlotNextNumber k index.val < k * (4 * k) ∧
      radialBlueSlotPrevNumber k index.val < k * (4 * k) := by
  rw [radialBlueSlotNextNumber_finalPerm k hk index,
    radialBlueSlotPrevNumber_finalPerm k hk index]
  exact ⟨(radialTileIndexedPerm k hk index).isLt,
    ((radialTileIndexedPerm k hk).symm index).isLt⟩

/-- The arithmetic formulas are inverse on valid numeric slots. -/
theorem radialBlueSlotNext_prev_number
    (k : ℕ) (hk : 0 < k)
    (index : Fin (k * (4 * k))) :
    radialBlueSlotNextNumber k
      (radialBlueSlotPrevNumber k index.val) = index.val := by
  rw [radialBlueSlotPrevNumber_finalPerm k hk index,
    radialBlueSlotNextNumber_finalPerm k hk
      ((radialTileIndexedPerm k hk).symm index)]
  simp

theorem radialBlueSlotPrev_next_number
    (k : ℕ) (hk : 0 < k)
    (index : Fin (k * (4 * k))) :
    radialBlueSlotPrevNumber k
      (radialBlueSlotNextNumber k index.val) = index.val := by
  rw [radialBlueSlotNextNumber_finalPerm k hk index,
    radialBlueSlotPrevNumber_finalPerm k hk
      (radialTileIndexedPerm k hk index)]
  simp

end Undec.Core.Holant.Problem
