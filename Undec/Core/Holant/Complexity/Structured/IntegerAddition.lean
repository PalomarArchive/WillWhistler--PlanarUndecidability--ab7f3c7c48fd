module

public import Undec.Core.Holant.Complexity.Structured.IntegerArithmetic
public import Mathlib.Tactic

/-!
# Signed-magnitude integer addition

Same-sign magnitudes add. For opposite signs, the larger magnitude is
reduced by the smaller and supplies the result's sign. The canonical
signed-magnitude decoder turns a zero difference into integer zero.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

/-- The elementary signed-magnitude addition rule. -/
def signedMagnitudeAdd
    (first second : Bool × ℕ) : Bool × ℕ :=
  if first.1 = second.1 then
    (first.1, first.2 + second.2)
  else
    (if first.2 < second.2 then second.1 else first.1,
      if first.2 < second.2 then
        second.2 - first.2
      else first.2 - second.2)

theorem integerOfSignedMagnitude_add
    (first second : Bool × ℕ) :
    integerOfSignedMagnitude
        (signedMagnitudeAdd first second) =
      integerOfSignedMagnitude first +
        integerOfSignedMagnitude second := by
  rcases first with ⟨firstSign, firstMagnitude⟩
  rcases second with ⟨secondSign, secondMagnitude⟩
  cases firstSign <;> cases secondSign
  · simp [signedMagnitudeAdd, Nat.cast_add]
  · by_cases h : firstMagnitude < secondMagnitude
    · have hle : firstMagnitude ≤ secondMagnitude := Nat.le_of_lt h
      simp [signedMagnitudeAdd, h,
        integerOfSignedMagnitude_true,
        Nat.cast_sub hle]; omega
    · have hle : secondMagnitude ≤ firstMagnitude := by omega
      simp [signedMagnitudeAdd, h,
        integerOfSignedMagnitude_true,
        Nat.cast_sub hle]; omega
  · by_cases h : firstMagnitude < secondMagnitude
    · have hle : firstMagnitude ≤ secondMagnitude := Nat.le_of_lt h
      simp [signedMagnitudeAdd, h,
        integerOfSignedMagnitude_true,
        Nat.cast_sub hle]; omega
    · have hle : secondMagnitude ≤ firstMagnitude := by omega
      simp [signedMagnitudeAdd, h,
        integerOfSignedMagnitude_true,
        Nat.cast_sub hle]; omega
  · simp [signedMagnitudeAdd,
      integerOfSignedMagnitude_true, Nat.cast_add]; omega

/-- Canonical signed-integer addition has a polynomial-time standard TM2
implementation assembled from the existing natural and routing programs. -/
noncomputable def integerAddition :
    Program (ℤ × ℤ) ℤ
      (prodBitEncoding intBitEncoding intBitEncoding)
      intBitEncoding := by
  let tagged :=
    prodBitEncoding boolBitEncoding natBitEncoding
  let inputs :=
    integerSignedMagnitudeProgram.parallel
      integerSignedMagnitudeProgram
  let first := projectFirst tagged tagged
  let second := projectSecond tagged tagged
  let firstSign :=
    (projectFirst boolBitEncoding natBitEncoding).comp first
  let secondSign :=
    (projectFirst boolBitEncoding natBitEncoding).comp second
  let firstMagnitude :=
    (projectSecond boolBitEncoding natBitEncoding).comp first
  let secondMagnitude :=
    (projectSecond boolBitEncoding natBitEncoding).comp second
  let equalSigns :=
    ofFiniteDomain
      (prodBitEncoding boolBitEncoding boolBitEncoding)
      boolBitEncoding
      (fun signs : Bool × Bool =>
        decide (signs.1 = signs.2))
  let sameSign :=
    equalSigns.comp (firstSign.fanout secondSign)
  let firstLess :=
    lessThan.comp
      (firstMagnitude.fanout secondMagnitude)
  let sum :=
    add.comp (firstMagnitude.fanout secondMagnitude)
  let firstMinusSecond :=
    subtract.comp
      (firstMagnitude.fanout secondMagnitude)
  let secondMinusFirst :=
    subtract.comp
      (secondMagnitude.fanout firstMagnitude)
  let differenceMagnitude :=
    (selectByBool natBitEncoding).comp
      (firstLess.fanout
        (secondMinusFirst.fanout firstMinusSecond))
  let differenceSign :=
    (selectByBool boolBitEncoding).comp
      (firstLess.fanout
        (secondSign.fanout firstSign))
  let sameSignResult := firstSign.fanout sum
  let differentSignResult :=
    differenceSign.fanout differenceMagnitude
  let signedResult :=
    (selectByBool tagged).comp
      (sameSign.fanout
        (sameSignResult.fanout differentSignResult))
  exact
    (integerOfSignedMagnitudeProgram.comp
      (signedResult.comp inputs)).transport
        (fun input => input.1 + input.2)
        (by
          rintro ⟨left, right⟩
          have h :=
            integerOfSignedMagnitude_add
              (integerSignedMagnitude left)
              (integerSignedMagnitude right)
          simpa [tagged, inputs, first, second,
            firstSign, secondSign, firstMagnitude,
            secondMagnitude, equalSigns, sameSign,
            firstLess, sum, firstMinusSecond,
            secondMinusFirst, differenceMagnitude,
            differenceSign, sameSignResult,
            differentSignResult, signedResult,
            signedMagnitudeAdd] using h)

@[simp] theorem integerAddition_run
    (left right : ℤ) :
    integerAddition.run (left, right) =
      left + right :=
  rfl

/-- Negation follows from the integer multiplier with a fixed `-1`. -/
noncomputable def integerNegation :
    Program ℤ ℤ intBitEncoding intBitEncoding :=
  (integerMultiplication.comp
    ((Program.identity intBitEncoding).fanout
      (constant intBitEncoding intBitEncoding (-1)))).transport
        (fun value => -value)
        (by intro value; simp)

@[simp] theorem integerNegation_run (value : ℤ) :
    integerNegation.run value = -value :=
  rfl

/-- Subtraction is addition after negating the second operand. -/
noncomputable def integerSubtraction :
    Program (ℤ × ℤ) ℤ
      (prodBitEncoding intBitEncoding intBitEncoding)
      intBitEncoding := by
  let first := projectFirst intBitEncoding intBitEncoding
  let second := projectSecond intBitEncoding intBitEncoding
  exact
    (integerAddition.comp
      (first.fanout (integerNegation.comp second))).transport
        (fun input => input.1 - input.2)
        (by rintro ⟨left, right⟩;
            simp [first, second, sub_eq_add_neg])

@[simp] theorem integerSubtraction_run
    (left right : ℤ) :
    integerSubtraction.run (left, right) =
      left - right :=
  rfl

end Undec.Core.Holant.Complexity.Structured
