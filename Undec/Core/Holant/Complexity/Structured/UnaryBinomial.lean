module

public import Undec.Core.Holant.Complexity.Structured.UnaryFactorial
public import Undec.Core.Holant.Complexity.Structured.NaturalDivision
public import Undec.Core.Holant.Complexity.Structured.FramedListSplitAt
public import Undec.Core.Holant.Complexity.Structured.FramedListLength
public import Undec.Core.Holant.Complexity.Structured.Conditional
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Binomial coefficients from physical marker lists

Both arguments are represented by lists of unit markers. This lets the
factorial and division programs run with a cost polynomial in the actual
input length. The program is total when the second length exceeds the
first, returning zero as `Nat.choose` does.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

local notation "U" => listBitEncoding unitBitEncoding
local notation "N" => natBitEncoding
local notation "Input" => prodBitEncoding U U

/-- A standard-TM2 program for `Nat.choose`, with both arguments
represented by physical marker lists. -/
noncomputable def chooseFromMarkers :
    Program (List Unit × List Unit) ℕ Input N := by
  let first : Program _ (List Unit) Input U := projectFirst U U
  let second : Program _ (List Unit) Input U := projectSecond U U
  let firstLength : Program _ ℕ Input N :=
    (lengthFramedList unitBitEncoding).comp first
  let secondLength : Program _ ℕ Input N :=
    (lengthFramedList unitBitEncoding).comp second
  let firstFactorial : Program _ ℕ Input N :=
    factorialFromMarkers.comp first
  let secondFactorial : Program _ ℕ Input N :=
    factorialFromMarkers.comp second
  let remaining : Program _ (List Unit) Input U :=
    (dropVariableFramedList unitBitEncoding).comp
      (secondLength.fanout first)
  let remainingFactorial : Program _ ℕ Input N :=
    factorialFromMarkers.comp remaining
  let denominator : Program _ ℕ Input N :=
    multiplication.comp (secondFactorial.fanout remainingFactorial)
  let quotient : Program _ ℕ Input N :=
    (projectFirst N N).comp
      (naturalDivMod.comp (firstFactorial.fanout denominator))
  let above : Program _ Bool Input boolBitEncoding :=
    lessThan.comp (firstLength.fanout secondLength)
  let zero := constant Input N 0
  exact (selectByBool N).comp
    (above.fanout (zero.fanout quotient))

@[simp] theorem chooseFromMarkers_run
    (first second : List Unit) :
    chooseFromMarkers.run (first, second) =
      first.length.choose second.length := by
  simp [chooseFromMarkers]
  by_cases h : second.length ≤ first.length
  · rw [ite_eq_right (Nat.not_lt.mpr h),
      Nat.choose_eq_factorial_div_factorial h]
  · have hlt : first.length < second.length := Nat.lt_of_not_ge h
    rw [ite_eq_left hlt, Nat.choose_eq_zero_of_lt hlt]

end Undec.Core.Holant.Complexity.Structured
