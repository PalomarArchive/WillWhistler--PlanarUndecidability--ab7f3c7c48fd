module

public import Undec.Core.Holant.Problem.PlanarPottsRadialRedSiteNumbers
public import Undec.Core.Holant.Complexity.Structured.NaturalMultiplication
public import Undec.Core.Holant.Complexity.Structured.Conditional

/-!
# Physical arithmetic for one radial red site

The entry machine receives a binary width, tile number and red-edge
number. Its fixed arithmetic formula matches the certified numeric
site lookup at every positive width.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "Pair" => prodBitEncoding N N
local notation "Input" => prodBitEncoding Pair N

/-- Total arithmetic formula for a red site in a numbered tile. -/
def radialRedSiteEntryNumber (k tile red : ℕ) : ℕ :=
  tile * (12 * k * k + 4 * k) + radialTileRedSiteNumber k red

/-- Standard-TM2 computation of one red site's numeric original dart. -/
noncomputable def radialRedSiteEntryProgram :
    Program ((ℕ × ℕ) × ℕ) ℕ Input N := by
  let first : Program _ (ℕ × ℕ) Input Pair :=
    projectFirst Pair N
  let k : Program _ ℕ Input N :=
    (projectFirst N N).comp first
  let tile : Program _ ℕ Input N :=
    (projectSecond N N).comp first
  let red : Program _ ℕ Input N :=
    projectSecond Pair N
  let two : Program _ ℕ Input N := constant Input N 2
  let three : Program _ ℕ Input N := constant Input N 3
  let four : Program _ ℕ Input N := constant Input N 4
  let twelve : Program _ ℕ Input N := constant Input N 12
  let kSquared : Program _ ℕ Input N :=
    multiplication.comp (k.fanout k)
  let fourK : Program _ ℕ Input N :=
    multiplication.comp (four.fanout k)
  let twelveK2 : Program _ ℕ Input N :=
    multiplication.comp (twelve.fanout kSquared)
  let stride : Program _ ℕ Input N :=
    add.comp (twelveK2.fanout fourK)
  let offset : Program _ ℕ Input N :=
    multiplication.comp (tile.fanout stride)
  let boundary : Program _ ℕ Input N :=
    add.comp
      ((multiplication.comp (three.fanout red)).fanout two)
  let afterBoundary : Program _ ℕ Input N :=
    subtract.comp (red.fanout fourK)
  let internalIndex : Program _ ℕ Input N :=
    add.comp (fourK.fanout
      (multiplication.comp (two.fanout afterBoundary)))
  let internal : Program _ ℕ Input N :=
    add.comp
      ((multiplication.comp (three.fanout internalIndex)).fanout two)
  let isBoundary : Program _ Bool Input boolBitEncoding :=
    lessThan.comp (red.fanout fourK)
  let sitePart : Program _ ℕ Input N :=
    (selectByBool N).comp
      (isBoundary.fanout (boundary.fanout internal))
  exact add.comp (offset.fanout sitePart)

@[simp] theorem radialRedSiteEntryProgram_run
    (k tile red : ℕ) :
    radialRedSiteEntryProgram.run ((k, tile), red) =
      radialRedSiteEntryNumber k tile red := by
  simp [radialRedSiteEntryProgram, radialRedSiteEntryNumber,
    radialTileRedSiteNumber] <;> ring <;> simp

/-- The physical entry equals the chosen red dart in the certified
repeated map. -/
theorem radialRedSiteEntryProgram_correct
    (k : ℕ) (hk : 0 < k) (count : ℕ)
    (tile : Fin count)
    (red : Fin (4 * k + RadialRedSiteDartCount k)) :
    radialRedSiteEntryProgram.run
        ((k, tile.val), red.val) =
      (radialRepeatedRedEdgeNumericSiteAt
        k hk count tile red).val := by
  rw [radialRedSiteEntryProgram_run,
    radialRepeatedRedEdgeNumericSiteAt_val,
    radialTileDartCount_eq k hk]
  unfold radialRedSiteEntryNumber
  ring

end Undec.Core.Holant.Problem
