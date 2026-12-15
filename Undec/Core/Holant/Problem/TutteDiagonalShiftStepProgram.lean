module

public import Undec.Core.Holant.Problem.TutteDiagonalMonicDivisionStepProgram
public import Undec.Core.Holant.Complexity.Structured.FramedListZipDefault
public import Undec.Core.Holant.Complexity.Structured.FramedListSingleton
public import Undec.Core.Holant.Complexity.Structured.FramedListSet

/-!
# Physical Horner step for shifting an integer polynomial by one

For an ascending coefficient vector `a` representing `A(s)`, the next
Horner state is `coefficient + (1+s)A(s)`. Its coefficients are obtained
by adding `a++[0]` to `0::a`, then adding the new constant term. This
module supplies the standard-TM2 local operation.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "I" => intBitEncoding
local notation "IL" => listBitEncoding I
local notation "Input" => prodBitEncoding I IL

/-- Total ascending-vector Horner operation. -/
def diagonalShiftStep (coefficient : ℤ)
    (ascending : List ℤ) : List ℤ :=
  let left := ascending ++ [0]
  let right := 0 :: ascending
  let summed := left.mapIdx
    (fun index value => value + right[index]?.getD 0)
  summed.set 0 (summed[0]?.getD 0 + coefficient)

@[simp] theorem diagonalShiftStep_nil (coefficient : ℤ) :
    diagonalShiftStep coefficient [] = [coefficient] := by
  simp [diagonalShiftStep]

theorem diagonalShiftStep_cons (coefficient first : ℤ)
    (rest : List ℤ) :
    diagonalShiftStep coefficient (first :: rest) =
      (first + coefficient) :: diagonalShiftStep first rest := by
  cases rest with
  | nil => simp [diagonalShiftStep]
  | cons second tail =>
      simp [diagonalShiftStep, List.mapIdx_cons]

/-- The costed local Horner step, using framed list append, indexed zip,
integer addition and one framed update. -/
noncomputable def diagonalShiftStepProgram :
    Program (ℤ × List ℤ) (List ℤ) Input IL := by
  let coefficient : Program _ ℤ Input I := projectFirst I IL
  let ascending : Program _ (List ℤ) Input IL := projectSecond I IL
  let zeroList : Program _ (List ℤ) Input IL :=
    (singletonFramedList I).comp (constant Input I 0)
  let left : Program _ (List ℤ) Input IL :=
    (appendFramedList I).comp (ascending.fanout zeroList)
  let right : Program _ (List ℤ) Input IL :=
    (appendFramedList I).comp (zeroList.fanout ascending)
  let pairs : Program _ (List (ℤ × ℤ)) Input
      (listBitEncoding (prodBitEncoding I I)) :=
    (zipFramedListsWithDefault I I 0).comp
      (left.fanout right)
  let summed : Program _ (List ℤ) Input IL :=
    (mapFramedList integerAddition).comp pairs
  let first : Program _ ℤ Input I :=
    (selectFramedListGetD I 0).comp
      ((constant Input N 0).fanout summed)
  let changed : Program _ ℤ Input I :=
    integerAddition.comp (first.fanout coefficient)
  exact (setFramedList I).comp
    (((constant Input N 0).fanout changed).fanout summed)

@[simp] theorem diagonalShiftStepProgram_run
    (coefficient : ℤ) (ascending : List ℤ) :
    diagonalShiftStepProgram.run (coefficient, ascending) =
      diagonalShiftStep coefficient ascending := by
  have hmap :
      (ascending.mapIdx fun index first =>
        integerAddition.run
          (first, (0 :: ascending)[index]?.getD 0)) =
      ascending.mapIdx fun index first =>
        first + (0 :: ascending)[index]?.getD 0 := by
    apply List.ext_getElem
    · simp
    · intro index hleft hright
      simp [List.getElem_mapIdx, integerAddition_run]
  have hmap2 :
      (ascending.mapIdx fun index first =>
        (first, (0 :: ascending)[index]?.getD 0)).map
          integerAddition.run =
      ascending.mapIdx fun index first =>
        integerAddition.run
          (first, (0 :: ascending)[index]?.getD 0) := by
    apply List.ext_getElem
    · simp
    · intro index hleft hright
      simp [List.getElem_mapIdx]
  simp [diagonalShiftStepProgram, diagonalShiftStep]
  simp only [hmap2, hmap]

end Undec.Core.Holant.Problem
