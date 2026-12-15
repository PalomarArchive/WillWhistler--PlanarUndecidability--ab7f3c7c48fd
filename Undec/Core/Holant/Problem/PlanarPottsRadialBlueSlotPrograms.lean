module

public import Undec.Core.Holant.Problem.PlanarPottsRadialDirectBlueSlot
public import Undec.Core.Holant.Complexity.Structured.NaturalDivision
public import Undec.Core.Holant.Complexity.Structured.NaturalMultiplication
public import Undec.Core.Holant.Complexity.Structured.Conditional
public import Mathlib.Tactic

/-!
# Standard binary machines for radial blue slot arithmetic

Both directions first decode the band, row and position by binary
division. Their finite branch tables then use certified comparison,
addition, subtraction, multiplication and Boolean selection machines.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
private abbrev B := boolBitEncoding
local notation "Pair" => prodBitEncoding N N
private abbrev Triple := prodBitEncoding N Pair
private abbrev Quad := prodBitEncoding N Triple

/-- Physical quotient/remainder decoder for a numeric blue slot. -/
private noncomputable def radialBlueSlotDecodeProgram :
    Program (ℕ × ℕ) (ℕ × (ℕ × (ℕ × ℕ))) Pair Quad := by
  let width : Program (ℕ × ℕ) ℕ Pair N := projectFirst N N
  let index : Program (ℕ × ℕ) ℕ Pair N := projectSecond N N
  let twoWidth := add.comp (width.fanout width)
  let fourWidth := add.comp (twoWidth.fanout twoWidth)
  let bandWithin := naturalDivMod.comp (index.fanout fourWidth)
  let band := (projectFirst N N).comp bandWithin
  let within := (projectSecond N N).comp bandWithin
  let rowPosition := naturalDivMod.comp (within.fanout width)
  let row := (projectFirst N N).comp rowPosition
  let position := (projectSecond N N).comp rowPosition
  exact width.fanout (band.fanout (row.fanout position))

private theorem radialBlueSlotDecodeProgram_run (k index : ℕ) :
    radialBlueSlotDecodeProgram.run (k, index) =
      (k, (index / (4 * k),
        ((index % (4 * k)) / k,
          (index % (4 * k)) % k))) := by
  simp [radialBlueSlotDecodeProgram,
    show k + k + (k + k) = 4 * k by omega]

/-- Physical encoder for one decoded `(width, band, row, position)`. -/
private noncomputable def radialBlueSlotEncodeProgram :
    Program (ℕ × (ℕ × (ℕ × ℕ))) ℕ Quad N := by
  let width : Program (ℕ × (ℕ × (ℕ × ℕ))) ℕ Quad N :=
    projectFirst N Triple
  let rest : Program (ℕ × (ℕ × (ℕ × ℕ)))
      (ℕ × (ℕ × ℕ)) Quad Triple :=
    projectSecond N Triple
  let band := (projectFirst N Pair).comp rest
  let rowPosition := (projectSecond N Pair).comp rest
  let row := (projectFirst N N).comp rowPosition
  let position := (projectSecond N N).comp rowPosition
  let twoWidth := add.comp (width.fanout width)
  let fourWidth := add.comp (twoWidth.fanout twoWidth)
  let bandBase := multiplication.comp (fourWidth.fanout band)
  let rowBase := multiplication.comp (width.fanout row)
  let sum := add.comp (bandBase.fanout rowBase)
  exact (add.comp (sum.fanout position)).transport
    (fun packet => radialBlueSlotNumber
      packet.1 packet.2.1 packet.2.2.1 packet.2.2.2)
    (by
      rintro ⟨k, b, r, p⟩
      simp [radialBlueSlotNumber, width, rest, band,
        rowPosition, row, position, twoWidth, fourWidth,
        bandBase, rowBase, sum]
      omega)

private theorem radialBlueSlotEncodeProgram_run
    (k band row position : ℕ) :
    radialBlueSlotEncodeProgram.run
      (k, (band, (row, position))) =
        radialBlueSlotNumber k band row position := rfl

private abbrev Decoded := ℕ × (ℕ × (ℕ × ℕ))

private def radialBlueNextDecoded (packet : Decoded) : ℕ :=
  let k := packet.1
  let band := packet.2.1
  let row := packet.2.2.1
  let position := packet.2.2.2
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

/-- Physical branch table for the decoded successor coordinates. -/
private noncomputable def radialBlueNextDecodedProgram :
    Program Decoded ℕ Quad N := by
  let width : Program Decoded ℕ Quad N := projectFirst N Triple
  let rest : Program Decoded (ℕ × (ℕ × ℕ)) Quad Triple :=
    projectSecond N Triple
  let band := (projectFirst N Pair).comp rest
  let rowPosition := (projectSecond N Pair).comp rest
  let row := (projectFirst N N).comp rowPosition
  let position := (projectSecond N N).comp rowPosition
  let zero : Program Decoded ℕ Quad N := constant Quad N 0
  let one : Program Decoded ℕ Quad N := constant Quad N 1
  let two : Program Decoded ℕ Quad N := constant Quad N 2
  let three : Program Decoded ℕ Quad N := constant Quad N 3
  let plusPosition := add.comp (position.fanout one)
  let minusPosition := subtract.comp (position.fanout one)
  let plusBand := add.comp (band.fanout one)
  let minusBand := subtract.comp (band.fanout one)
  let lastPosition := subtract.comp (width.fanout one)
  let rowZero := equal.comp (row.fanout zero)
  let rowOne := equal.comp (row.fanout one)
  let rowTwo := equal.comp (row.fanout two)
  let positionZero := equal.comp (position.fanout zero)
  let bandZero := equal.comp (band.fanout zero)
  let positionRegular := lessThan.comp (plusPosition.fanout width)
  let positionLast := equal.comp (plusPosition.fanout width)
  let bandNonfinal := lessThan.comp (plusBand.fanout width)
  let both := ofFiniteDomain (prodBitEncoding B B) B
    (fun flags : Bool × Bool => flags.1 && flags.2)
  let seam := both.comp (positionLast.fanout bandNonfinal)
  let make (b r p : Program Decoded ℕ Quad N) :
      Program Decoded ℕ Quad N :=
    radialBlueSlotEncodeProgram.comp
      (width.fanout (b.fanout (r.fanout p)))
  let choose (condition : Program Decoded Bool Quad B)
      (yes no : Program Decoded ℕ Quad N) :
      Program Decoded ℕ Quad N :=
    (selectByBool N).comp (condition.fanout (yes.fanout no))
  let first := choose positionRegular
    (make band two plusPosition)
    (choose bandZero
      (make band three zero)
      (make minusBand three lastPosition))
  let second := choose seam
    (make plusBand three zero)
    (choose positionZero
      (make band two zero)
      (make band three position))
  let fourth := choose positionZero
    (make band one lastPosition)
    (make band one minusPosition)
  exact choose rowZero first
    (choose rowOne second
      (choose rowTwo (make band zero position) fourth))

private theorem radialBlueNextDecodedProgram_run
    (packet : Decoded) :
    radialBlueNextDecodedProgram.run packet =
      radialBlueNextDecoded packet := by
  rcases packet with ⟨k, b, r, p⟩
  simp [radialBlueNextDecodedProgram, radialBlueNextDecoded,
    radialBlueSlotEncodeProgram_run]

private theorem radialBlueNextDecoded_eq_number (k index : ℕ) :
    radialBlueNextDecoded
        (radialBlueSlotDecodeProgram.run (k, index)) =
      radialBlueSlotNextNumber k index := by
  rw [radialBlueSlotDecodeProgram_run]
  rfl

/-- Standard TM2 program for the direct numeric blue successor. -/
@[no_expose]
noncomputable def radialBlueSlotNextProgram :
    Program (ℕ × ℕ) ℕ Pair N :=
  (radialBlueNextDecodedProgram.comp
    radialBlueSlotDecodeProgram).transport
      (fun input => radialBlueSlotNextNumber input.1 input.2)
      (by
        rintro ⟨k, index⟩
        simpa only [Program.comp_run,
          radialBlueNextDecodedProgram_run] using
          radialBlueNextDecoded_eq_number k index)

@[simp] theorem radialBlueSlotNextProgram_run (k index : ℕ) :
    radialBlueSlotNextProgram.run (k, index) =
      radialBlueSlotNextNumber k index := by
  simp only [radialBlueSlotNextProgram, Program.transport_run]

private def radialBluePrevDecoded (packet : Decoded) : ℕ :=
  let k := packet.1
  let band := packet.2.1
  let row := packet.2.2.1
  let position := packet.2.2.2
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

/-- Physical branch table for the decoded predecessor coordinates. -/
private noncomputable def radialBluePrevDecodedProgram :
    Program Decoded ℕ Quad N := by
  let width : Program Decoded ℕ Quad N := projectFirst N Triple
  let rest : Program Decoded (ℕ × (ℕ × ℕ)) Quad Triple :=
    projectSecond N Triple
  let band := (projectFirst N Pair).comp rest
  let rowPosition := (projectSecond N Pair).comp rest
  let row := (projectFirst N N).comp rowPosition
  let position := (projectSecond N N).comp rowPosition
  let zero : Program Decoded ℕ Quad N := constant Quad N 0
  let one : Program Decoded ℕ Quad N := constant Quad N 1
  let two : Program Decoded ℕ Quad N := constant Quad N 2
  let three : Program Decoded ℕ Quad N := constant Quad N 3
  let plusPosition := add.comp (position.fanout one)
  let minusPosition := subtract.comp (position.fanout one)
  let plusBand := add.comp (band.fanout one)
  let minusBand := subtract.comp (band.fanout one)
  let lastPosition := subtract.comp (width.fanout one)
  let rowZero := equal.comp (row.fanout zero)
  let rowOne := equal.comp (row.fanout one)
  let rowTwo := equal.comp (row.fanout two)
  let positionZero := equal.comp (position.fanout zero)
  let bandZero := equal.comp (band.fanout zero)
  let positionLast := equal.comp (plusPosition.fanout width)
  let bandNonfinal := lessThan.comp (plusBand.fanout width)
  let both := ofFiniteDomain (prodBitEncoding B B) B
    (fun flags : Bool × Bool => flags.1 && flags.2)
  let seam := both.comp (positionLast.fanout bandNonfinal)
  let make (b r p : Program Decoded ℕ Quad N) :
      Program Decoded ℕ Quad N :=
    radialBlueSlotEncodeProgram.comp
      (width.fanout (b.fanout (r.fanout p)))
  let choose (condition : Program Decoded Bool Quad B)
      (yes no : Program Decoded ℕ Quad N) :
      Program Decoded ℕ Quad N :=
    (selectByBool N).comp (condition.fanout (yes.fanout no))
  let secondPosition := choose positionLast zero plusPosition
  let third := choose positionZero
    (make band one zero)
    (make band zero minusPosition)
  let fourthZero := choose bandZero
    (make band zero lastPosition)
    (make minusBand one lastPosition)
  let fourthOther := choose seam
    (make plusBand zero lastPosition)
    (make band one position)
  let fourth := choose positionZero fourthZero fourthOther
  exact choose rowZero (make band two position)
    (choose rowOne (make band three secondPosition)
      (choose rowTwo third fourth))

private theorem radialBluePrevDecodedProgram_run
    (packet : Decoded) :
    radialBluePrevDecodedProgram.run packet =
      radialBluePrevDecoded packet := by
  rcases packet with ⟨k, b, r, p⟩
  simp [radialBluePrevDecodedProgram, radialBluePrevDecoded,
    radialBlueSlotEncodeProgram_run]

private theorem radialBluePrevDecoded_eq_number (k index : ℕ) :
    radialBluePrevDecoded
        (radialBlueSlotDecodeProgram.run (k, index)) =
      radialBlueSlotPrevNumber k index := by
  rw [radialBlueSlotDecodeProgram_run]
  rfl

/-- Standard TM2 program for the direct numeric blue predecessor. -/
@[no_expose]
noncomputable def radialBlueSlotPrevProgram :
    Program (ℕ × ℕ) ℕ Pair N :=
  (radialBluePrevDecodedProgram.comp
    radialBlueSlotDecodeProgram).transport
      (fun input => radialBlueSlotPrevNumber input.1 input.2)
      (by
        rintro ⟨k, index⟩
        simpa only [Program.comp_run,
          radialBluePrevDecodedProgram_run] using
          radialBluePrevDecoded_eq_number k index)

@[simp] theorem radialBlueSlotPrevProgram_run (k index : ℕ) :
    radialBlueSlotPrevProgram.run (k, index) =
      radialBlueSlotPrevNumber k index := by
  simp only [radialBlueSlotPrevProgram, Program.transport_run]

/-- Both standard-machine programs agree with the final blue
permutation and its inverse on the exact finite slot range. -/
theorem radialBlueSlotPrograms_finalPerm
    (k : ℕ) (hk : 0 < k)
    (index : Fin (k * (4 * k))) :
    radialBlueSlotNextProgram.run (k, index.val) =
        (radialTileIndexedPerm k hk index).val ∧
      radialBlueSlotPrevProgram.run (k, index.val) =
        ((radialTileIndexedPerm k hk).symm index).val := by
  exact ⟨(radialBlueSlotNextProgram_run k index.val).trans
      (radialBlueSlotNextNumber_finalPerm k hk index),
    (radialBlueSlotPrevProgram_run k index.val).trans
      (radialBlueSlotPrevNumber_finalPerm k hk index)⟩

end Undec.Core.Holant.Problem
