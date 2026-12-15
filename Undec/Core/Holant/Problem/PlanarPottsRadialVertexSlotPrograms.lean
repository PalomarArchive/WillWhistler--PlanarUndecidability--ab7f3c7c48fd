module

public import Undec.Core.Holant.Problem.PlanarPottsRadialDirectVertexSlot
public import Undec.Core.Holant.Complexity.Structured.NaturalDivision
public import Undec.Core.Holant.Complexity.Structured.NaturalMultiplication
public import Undec.Core.Holant.Complexity.Structured.Conditional
public import Mathlib.Tactic

/-!
# Standard binary machines for radial vertex and slot conversion

The two tables are compiled from binary addition, subtraction,
multiplication, division, comparison, and Boolean selection machines.
Their run laws hold on every natural input, including zero width.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
private abbrev B := boolBitEncoding
local notation "Pair" => prodBitEncoding N N
private abbrev Triple := prodBitEncoding N Pair
private abbrev Quad := prodBitEncoding N Triple

/-- Physical encoder of a width, band, row, and position. -/
private noncomputable def radialVertexSlotEncodeProgram :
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

private theorem radialVertexSlotEncodeProgram_run
    (k band row position : ℕ) :
    radialVertexSlotEncodeProgram.run
      (k, (band, (row, position))) =
        radialBlueSlotNumber k band row position := rfl

/-- Arithmetic branch circuit for converting a full-tile vertex number
to a blue slot number. -/
private noncomputable def radialVertexToSlotCircuitProgram :
    Program (ℕ × ℕ) ℕ Pair N := by
  let width : Program (ℕ × ℕ) ℕ Pair N := projectFirst N N
  let vertex : Program (ℕ × ℕ) ℕ Pair N := projectSecond N N
  let zero : Program (ℕ × ℕ) ℕ Pair N := constant Pair N 0
  let one : Program (ℕ × ℕ) ℕ Pair N := constant Pair N 1
  let two : Program (ℕ × ℕ) ℕ Pair N := constant Pair N 2
  let three : Program (ℕ × ℕ) ℕ Pair N := constant Pair N 3
  let twoWidth := add.comp (width.fanout width)
  let fourWidth := add.comp (twoWidth.fanout twoWidth)
  let lastWidth := subtract.comp (width.fanout one)
  let atBoundary := lessThan.comp (vertex.fanout fourWidth)
  let boundaryCode := naturalDivMod.comp (vertex.fanout width)
  let side := (projectFirst N N).comp boundaryCode
  let index := (projectSecond N N).comp boundaryCode
  let sideZero := equal.comp (side.fanout zero)
  let sideOne := equal.comp (side.fanout one)
  let sideTwo := equal.comp (side.fanout two)
  let lastMinusIndex := subtract.comp (lastWidth.fanout index)
  let afterBoundary := subtract.comp (vertex.fanout fourWidth)
  let siteAndHalf := naturalDivMod.comp (afterBoundary.fanout two)
  let site := (projectFirst N N).comp siteAndHalf
  let half := (projectSecond N N).comp siteAndHalf
  let halfZero := equal.comp (half.fanout zero)
  let horizontalCount := multiplication.comp (lastWidth.fanout width)
  let isHorizontal := lessThan.comp (site.fanout horizontalCount)
  let horizontalCode := naturalDivMod.comp (site.fanout width)
  let horizontalFirst := (projectFirst N N).comp horizontalCode
  let horizontalSecond := (projectSecond N N).comp horizontalCode
  let horizontalNext := add.comp (horizontalFirst.fanout one)
  let verticalSite := subtract.comp (site.fanout horizontalCount)
  let verticalCode := naturalDivMod.comp (verticalSite.fanout lastWidth)
  let verticalFirst := (projectFirst N N).comp verticalCode
  let verticalSecond := (projectSecond N N).comp verticalCode
  let verticalNext := add.comp (verticalSecond.fanout one)
  let make (band row position : Program (ℕ × ℕ) ℕ Pair N) :
      Program (ℕ × ℕ) ℕ Pair N :=
    radialVertexSlotEncodeProgram.comp
      (width.fanout (band.fanout (row.fanout position)))
  let choose (condition : Program (ℕ × ℕ) Bool Pair B)
      (yes no : Program (ℕ × ℕ) ℕ Pair N) :
      Program (ℕ × ℕ) ℕ Pair N :=
    (selectByBool N).comp (condition.fanout (yes.fanout no))
  let boundary := choose sideZero
    (make lastWidth one lastMinusIndex)
    (choose sideOne
      (make index two zero)
      (choose sideTwo
        (make zero zero index)
        (make lastMinusIndex three zero)))
  let horizontal := choose halfZero
    (make horizontalNext zero horizontalSecond)
    (make horizontalFirst one horizontalSecond)
  let vertical := choose halfZero
    (make verticalFirst three verticalNext)
    (make verticalFirst two verticalNext)
  exact choose atBoundary boundary
    (choose isHorizontal horizontal vertical)

private theorem radialVertexToSlotCircuitProgram_run
    (k vertex : ℕ) :
    radialVertexToSlotCircuitProgram.run (k, vertex) =
      radialVertexToSlotNumber k vertex := by
  simp [radialVertexToSlotCircuitProgram,
    radialVertexSlotEncodeProgram_run,
    radialVertexToSlotNumber,
    show k + k + (k + k) = 4 * k by omega]

private noncomputable def radialVertexToSlotVerifiedProgram :
    Program (ℕ × ℕ) ℕ Pair N :=
  radialVertexToSlotCircuitProgram.transport
    (fun input => radialVertexToSlotNumber input.1 input.2)
    (by
      rintro ⟨k, vertex⟩
      exact radialVertexToSlotCircuitProgram_run k vertex)

/-- Standard TM2 program for the direct numeric vertex-to-slot table. -/
noncomputable def radialVertexToSlotProgram :
    Program (ℕ × ℕ) ℕ Pair N where
  run := fun input => radialVertexToSlotNumber input.1 input.2
  outputSize := by exact radialVertexToSlotVerifiedProgram.outputSize
  polytime := by exact radialVertexToSlotVerifiedProgram.polytime

@[simp] theorem radialVertexToSlotProgram_run (k vertex : ℕ) :
    radialVertexToSlotProgram.run (k, vertex) =
      radialVertexToSlotNumber k vertex := rfl

/-- Arithmetic branch circuit for converting a blue slot number to its
full-tile vertex number. -/
private noncomputable def radialSlotToVertexCircuitProgram :
    Program (ℕ × ℕ) ℕ Pair N := by
  let width : Program (ℕ × ℕ) ℕ Pair N := projectFirst N N
  let slot : Program (ℕ × ℕ) ℕ Pair N := projectSecond N N
  let zero : Program (ℕ × ℕ) ℕ Pair N := constant Pair N 0
  let one : Program (ℕ × ℕ) ℕ Pair N := constant Pair N 1
  let two : Program (ℕ × ℕ) ℕ Pair N := constant Pair N 2
  let three : Program (ℕ × ℕ) ℕ Pair N := constant Pair N 3
  let plus (a b : Program (ℕ × ℕ) ℕ Pair N) :
      Program (ℕ × ℕ) ℕ Pair N := add.comp (a.fanout b)
  let minus (a b : Program (ℕ × ℕ) ℕ Pair N) :
      Program (ℕ × ℕ) ℕ Pair N := subtract.comp (a.fanout b)
  let times (a b : Program (ℕ × ℕ) ℕ Pair N) :
      Program (ℕ × ℕ) ℕ Pair N := multiplication.comp (a.fanout b)
  let twice (a : Program (ℕ × ℕ) ℕ Pair N) :
      Program (ℕ × ℕ) ℕ Pair N := times two a
  let choose (condition : Program (ℕ × ℕ) Bool Pair B)
      (yes no : Program (ℕ × ℕ) ℕ Pair N) :
      Program (ℕ × ℕ) ℕ Pair N :=
    (selectByBool N).comp (condition.fanout (yes.fanout no))
  let twoWidth := plus width width
  let fourWidth := plus twoWidth twoWidth
  let lastWidth := minus width one
  let bandWithin := naturalDivMod.comp (slot.fanout fourWidth)
  let band := (projectFirst N N).comp bandWithin
  let within := (projectSecond N N).comp bandWithin
  let rowPosition := naturalDivMod.comp (within.fanout width)
  let row := (projectFirst N N).comp rowPosition
  let position := (projectSecond N N).comp rowPosition
  let horizontalCount := times lastWidth width
  let bandZero := equal.comp (band.fanout zero)
  let bandLast := equal.comp ((plus band one).fanout width)
  let rowZero := equal.comp (row.fanout zero)
  let rowOne := equal.comp (row.fanout one)
  let rowTwo := equal.comp (row.fanout two)
  let positionZero := equal.comp (position.fanout zero)
  let horizontalSite := plus (times band width) position
  let verticalSite := minus
    (plus (plus horizontalCount (times band lastWidth)) position) one
  let siteBase (site : Program (ℕ × ℕ) ℕ Pair N) :
      Program (ℕ × ℕ) ℕ Pair N := plus fourWidth (twice site)
  let first := choose bandZero
    (plus twoWidth position)
    (siteBase (plus (times (minus band one) width) position))
  let second := choose bandLast
    (minus lastWidth position)
    (plus (siteBase horizontalSite) one)
  let third := choose positionZero
    (plus width band)
    (plus (siteBase verticalSite) one)
  let fourth := choose positionZero
    (minus (minus (plus (times three width) width) one) band)
    (siteBase verticalSite)
  exact choose rowZero first
    (choose rowOne second (choose rowTwo third fourth))

private theorem radialSlotToVertexCircuitProgram_run
    (k slot : ℕ) :
    radialSlotToVertexCircuitProgram.run (k, slot) =
      radialSlotToVertexNumber k slot := by
  simp [radialSlotToVertexCircuitProgram,
    radialSlotToVertexNumber,
    show k + k = 2 * k by omega,
    show 2 * k + 2 * k = 4 * k by omega]

private noncomputable def radialSlotToVertexVerifiedProgram :
    Program (ℕ × ℕ) ℕ Pair N :=
  radialSlotToVertexCircuitProgram.transport
    (fun input => radialSlotToVertexNumber input.1 input.2)
    (by
      rintro ⟨k, slot⟩
      exact radialSlotToVertexCircuitProgram_run k slot)

/-- Standard TM2 program for the direct numeric slot-to-vertex table. -/
noncomputable def radialSlotToVertexProgram :
    Program (ℕ × ℕ) ℕ Pair N where
  run := fun input => radialSlotToVertexNumber input.1 input.2
  outputSize := by exact radialSlotToVertexVerifiedProgram.outputSize
  polytime := by exact radialSlotToVertexVerifiedProgram.polytime

@[simp] theorem radialSlotToVertexProgram_run (k slot : ℕ) :
    radialSlotToVertexProgram.run (k, slot) =
      radialSlotToVertexNumber k slot := rfl

/-- The two physical programs agree with the certified typed
vertex-to-slot equivalence and its inverse on valid numbers. -/
theorem radialVertexSlotPrograms_typed
    (k : ℕ) (hk : 0 < k)
    (vertex : Fin (RadialVertexDartCount k))
    (slot : Fin (k * (4 * k))) :
    radialVertexToSlotProgram.run (k, vertex.val) =
        (radialVertexSlotNumberEquiv k hk vertex).val ∧
      radialSlotToVertexProgram.run (k, slot.val) =
        ((radialVertexSlotNumberEquiv k hk).symm slot).val := by
  constructor
  · simp [radialVertexSlotNumberEquiv]
  · simp [radialVertexSlotNumberEquiv]

end Undec.Core.Holant.Problem
