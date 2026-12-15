module

public import Undec.Core.Holant.Problem.PlanarPottsRadialRotationEntryProgram
public import Undec.Core.Holant.Complexity.Structured.NaturalDivision
public import Undec.Core.Holant.Complexity.Structured.NaturalMultiplication
public import Undec.Core.Holant.Complexity.Structured.Conditional
public import Mathlib.Tactic

/-!
# Arithmetic red and leaf pairing of the radial tile

The first `4k` blue vertices have red darts paired with leaf darts.
Every later blue vertex is one of two consecutive ends of an internal
red edge. This arithmetic pairing is independent of the blue-cycle
successor and has a standard-TM2 entry program.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "Input" => prodBitEncoding N N

/-- Numeric red/leaf mate; blue modes are left fixed by this partial
table. The function is total on arbitrary natural input pairs. -/
def radialRedLeafEntryNumber (k dart : ℕ) : ℕ :=
  let vertex := dart / 3
  let mode := dart % 3
  if vertex < 4 * k * k then
    if mode = 2 then
      if vertex < 4 * k then
        12 * k * k + vertex
      else if (vertex - 4 * k) % 2 = 0 then
        dart + 3
      else
        dart - 3
    else dart
  else
    3 * (dart - 12 * k * k) + 2

/-- A standard two-tape machine computes one red or leaf pairing entry
from the binary width and dart number. -/
noncomputable def radialRedLeafEntryProgram :
    Program (ℕ × ℕ) ℕ Input N := by
  let width : Program (ℕ × ℕ) ℕ Input N := projectFirst N N
  let dart : Program (ℕ × ℕ) ℕ Input N := projectSecond N N
  let two : Program (ℕ × ℕ) ℕ Input N :=
    constant Input N 2
  let three : Program (ℕ × ℕ) ℕ Input N :=
    constant Input N 3
  let zero : Program (ℕ × ℕ) ℕ Input N :=
    constant Input N 0
  let twoK := add.comp (width.fanout width)
  let fourK := add.comp (twoK.fanout twoK)
  let kSquared := multiplication.comp (width.fanout width)
  let twoKSquared := add.comp (kSquared.fanout kSquared)
  let fourKSquared := add.comp (twoKSquared.fanout twoKSquared)
  let eightKSquared := add.comp (fourKSquared.fanout fourKSquared)
  let twelveKSquared := add.comp (eightKSquared.fanout fourKSquared)
  let vertexMode := naturalDivMod.comp (dart.fanout three)
  let vertex := (projectFirst N N).comp vertexMode
  let mode := (projectSecond N N).comp vertexMode
  let isMain := lessThan.comp (vertex.fanout fourKSquared)
  let isRed := equal.comp (mode.fanout two)
  let isBoundary := lessThan.comp (vertex.fanout fourK)
  let boundaryMate := add.comp (twelveKSquared.fanout vertex)
  let internal := subtract.comp (vertex.fanout fourK)
  let parity := (projectSecond N N).comp
    (naturalDivMod.comp (internal.fanout two))
  let isFirst := equal.comp (parity.fanout zero)
  let plusThree := add.comp (dart.fanout three)
  let minusThree := subtract.comp (dart.fanout three)
  let internalMate := (selectByBool N).comp
    (isFirst.fanout (plusThree.fanout minusThree))
  let redMate := (selectByBool N).comp
    (isBoundary.fanout (boundaryMate.fanout internalMate))
  let mainMate := (selectByBool N).comp
    (isRed.fanout (redMate.fanout dart))
  let leaf := subtract.comp (dart.fanout twelveKSquared)
  let twoLeaf := add.comp (leaf.fanout leaf)
  let threeLeaf := add.comp (twoLeaf.fanout leaf)
  let leafMate := add.comp (threeLeaf.fanout two)
  exact ((selectByBool N).comp
    (isMain.fanout (mainMate.fanout leafMate))).transport
      (fun input => radialRedLeafEntryNumber input.1 input.2)
      (by
        rintro ⟨k, index⟩
        have h12 :
            4 * k * k + 4 * k * k + 4 * k * k =
              12 * k * k := by ring
        simp [radialRedLeafEntryNumber,
          isMain, mainMate, isRed, redMate, isBoundary,
          boundaryMate, internalMate, isFirst, parity,
          internal, plusThree, minusThree,
          leafMate, threeLeaf, twoLeaf, leaf,
          twelveKSquared, eightKSquared, fourKSquared,
          twoKSquared, kSquared, fourK, twoK,
          vertex, mode, vertexMode, width, dart,
          zero, two, three,
          show k + k + (k + k) = 4 * k by omega,
          show k * k + k * k + (k * k + k * k) =
            4 * k * k by ring,
          h12]
        all_goals split_ifs <;> ring)

@[simp] theorem radialRedLeafEntryProgram_run
    (k dart : ℕ) :
    radialRedLeafEntryProgram.run (k, dart) =
      radialRedLeafEntryNumber k dart := rfl

end Undec.Core.Holant.Problem
