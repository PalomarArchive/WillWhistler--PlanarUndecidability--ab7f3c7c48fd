module

public import Undec.Core.Holant.Complexity.TM2.BinaryAddition.Run

/-!
# Binary-addition time and output bounds

This module bounds the exact raw-word run by a linear polynomial in the
physical self-delimiting input length and proves linear canonical output
growth.  It introduces no transition equations and no canonical-natural
specialisation.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryAddition

/-- Carry construction takes exactly two transitions per emitted raw sum
digit. -/
theorem buildTime_eq_two_mul_length
    (carry : Bool)
    (first second : List Bool) :
    buildTime first second =
      2 * (binarySumBits carry first second).length := by
  induction first generalizing carry second with
  | nil =>
      induction second generalizing carry with
      | nil =>
          simp [buildTime]
      | cons second seconds induction =>
          have tail :=
            induction
              (binaryCarryStep carry false second)
          simp only [buildTime,
            binarySumBits_nil_cons,
            List.length_cons] at tail ⊢
          omega
  | cons first firsts induction =>
      cases second with
      | nil =>
          have tail :=
            induction
              (binaryCarryStep carry first false) []
          simp only [buildTime,
            binarySumBits_cons_nil,
            List.length_cons] at tail ⊢
          omega
      | cons second seconds =>
          have tail :=
            induction
              (binaryCarryStep carry first second)
              seconds
          simp only [buildTime,
            binarySumBits_cons_cons,
            List.length_cons] at tail ⊢
          omega

/-- The exact complete run fits `4X+4` in the physical encoded input
length. -/
theorem additionTime_le
    (incomingCarry : Bool)
    (first second : List Bool) :
    additionTime incomingCarry first second ≤
      4 *
          (prodBitEncoding
              bitstringEncoding bitstringEncoding).size
            (first, second) +
        4 := by
  have build :=
    buildTime_eq_two_mul_length
      incomingCarry first second
  have digitLength :=
    binarySumBits_length_eq
      incomingCarry first second
  have maxBound :
      max first.length second.length ≤
        first.length + second.length :=
    Nat.max_le.mpr
      ⟨Nat.le_add_right first.length second.length,
        Nat.le_add_left second.length first.length⟩
  have carryBound :
      (binaryCarryOut
        incomingCarry first second).toNat ≤ 1 := by
    cases binaryCarryOut incomingCarry first second <;>
      decide
  simp only [prodBitEncoding_size,
    bitstringEncoding_size]
  unfold additionTime finishTime
  rw [build, digitLength]
  omega

/-- Raw-word addition output has at most one bit beyond the longer input
word. -/
theorem sumWords_size_le
    (incomingCarry : Bool)
    (first second : List Bool) :
    bitstringEncoding.size
        (sumWords incomingCarry (first, second)) ≤
      (prodBitEncoding
          bitstringEncoding bitstringEncoding).size
        (first, second) +
        1 := by
  have bound :=
    binarySumWords_length_le
      incomingCarry first second
  have maxBound :
      max first.length second.length ≤
        first.length + second.length :=
    Nat.max_le.mpr
      ⟨Nat.le_add_right first.length second.length,
        Nat.le_add_left second.length first.length⟩
  simp only [sumWords, bitstringEncoding_size,
    prodBitEncoding_size] at bound ⊢
  omega

/-- Raw-word addition has polynomial output size under its exact external
encodings. -/
theorem sumWords_polynomialOutputSize
    (incomingCarry : Bool) :
    PolynomialOutputSize
      (prodBitEncoding
        bitstringEncoding bitstringEncoding)
      bitstringEncoding
      (sumWords incomingCarry) := by
  refine ⟨1, 1, ?_⟩
  rintro ⟨first, second⟩
  have bound :=
    sumWords_size_le incomingCarry first second
  simpa using bound

end Undec.Core.Holant.Complexity.TM2BinaryAddition
