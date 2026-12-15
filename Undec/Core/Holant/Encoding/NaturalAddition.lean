module

public import Undec.Core.Holant.Encoding.Natural

/-!
# Addition of little-endian binary words

This module defines the representation-level carry scan used by Undec.Core.Holant's
binary-addition machine.  Inputs may be arbitrary little-endian Boolean
words.  The public result is always the canonical natural-number encoding of
the sum of their represented values, with an optional incoming unit carry.

The definitions are independent of any machine model.  Exact TM2 runs and
bit-complexity endpoints live in `Undec.Core.Holant.Complexity.TM2.BinaryAddition` and
`Undec.Core.Holant.Complexity.TM2.NaturalAddition`.
-/

@[expose] public section

namespace Undec.Core.Holant

/-- Outgoing carry of one binary-addition column. -/
def binaryCarryStep
    (carry first second : Bool) : Bool :=
  decide
    (2 ≤ first.toNat + second.toNat + carry.toNat)

/-- Output bit of one binary-addition column. -/
def binarySumBit
    (carry first second : Bool) : Bool :=
  decide
    ((first.toNat + second.toNat + carry.toNat) % 2 = 1)

/-- One addition column balances its input bits, output bit, and outgoing
carry exactly. -/
theorem binarySumBit_balance
    (carry first second : Bool) :
    (binarySumBit carry first second).toNat +
        2 * (binaryCarryStep carry first second).toNat =
      first.toNat + second.toNat + carry.toNat := by
  cases carry <;>
    cases first <;>
    cases second <;>
    decide

/-- Final carry after adding two finite little-endian words, padding the
shorter word with zero bits. -/
def binaryCarryOut :
    Bool → List Bool → List Bool → Bool
  | carry, [], [] => carry
  | carry, first :: firsts, [] =>
      binaryCarryOut
        (binaryCarryStep carry first false)
        firsts []
  | carry, [], second :: seconds =>
      binaryCarryOut
        (binaryCarryStep carry false second)
        [] seconds
  | carry, first :: firsts, second :: seconds =>
      binaryCarryOut
        (binaryCarryStep carry first second)
        firsts seconds
termination_by
  _ first second =>
    first.length + second.length

/-- Raw little-endian sum digits emitted by the padded column scan.  The
possible final carry is deliberately kept separate. -/
def binarySumBits :
    Bool → List Bool → List Bool → List Bool
  | _, [], [] => []
  | carry, first :: firsts, [] =>
      binarySumBit carry first false ::
        binarySumBits
          (binaryCarryStep carry first false)
          firsts []
  | carry, [], second :: seconds =>
      binarySumBit carry false second ::
        binarySumBits
          (binaryCarryStep carry false second)
          [] seconds
  | carry, first :: firsts, second :: seconds =>
      binarySumBit carry first second ::
        binarySumBits
          (binaryCarryStep carry first second)
          firsts seconds
termination_by
  _ first second =>
    first.length + second.length

@[simp]
theorem binarySumBits_nil_nil
    (carry : Bool) :
    binarySumBits carry [] [] = [] := by
  rw [binarySumBits.eq_def]

@[simp]
theorem binarySumBits_cons_nil
    (carry first : Bool)
    (firsts : List Bool) :
    binarySumBits carry (first :: firsts) [] =
      binarySumBit carry first false ::
        binarySumBits
          (binaryCarryStep carry first false)
          firsts [] := by
  rw [binarySumBits.eq_def]

@[simp]
theorem binarySumBits_nil_cons
    (carry second : Bool)
    (seconds : List Bool) :
    binarySumBits carry [] (second :: seconds) =
      binarySumBit carry false second ::
        binarySumBits
          (binaryCarryStep carry false second)
          [] seconds := by
  rw [binarySumBits.eq_def]

@[simp]
theorem binarySumBits_cons_cons
    (carry first second : Bool)
    (firsts seconds : List Bool) :
    binarySumBits
        carry (first :: firsts) (second :: seconds) =
      binarySumBit carry first second ::
        binarySumBits
          (binaryCarryStep carry first second)
          firsts seconds := by
  rw [binarySumBits.eq_def]

/-- Little-endian value distributes over append, with the second word
shifted by the length of the first. -/
theorem littleEndianValue_append
    (first second : List Bool) :
    littleEndianValue (first ++ second) =
      littleEndianValue first +
        2 ^ first.length * littleEndianValue second := by
  induction first with
  | nil =>
      simp [littleEndianValue]
  | cons bit first induction =>
      cases bit <;>
        simp [littleEndianValue, induction, pow_succ,
          Nat.mul_add, Nat.mul_comm,
          Nat.mul_assoc, Nat.add_assoc]

/-- Exact arithmetic invariant for the raw sum digits. -/
theorem binarySumBits_balance
    (carry : Bool)
    (first second : List Bool) :
    littleEndianValue
          (binarySumBits carry first second) +
        2 ^
            (binarySumBits
              carry first second).length *
          (binaryCarryOut carry first second).toNat =
      littleEndianValue first +
        littleEndianValue second +
        carry.toNat := by
  fun_induction binaryCarryOut carry first second with
  | case1 carry =>
      cases carry <;>
        simp [binarySumBits_nil_nil,
          littleEndianValue]
  | case2 carry first firsts induction =>
      have hbit :=
        binarySumBit_balance carry first false
      simp only [binarySumBits_cons_nil,
        littleEndianValue, List.length_cons]
      cases hfinal :
          binaryCarryOut
            (binaryCarryStep carry first false)
            firsts [] <;>
        simp only [hfinal, Bool.toNat_false,
          Bool.toNat_true, Nat.mul_zero,
          Nat.mul_one, Nat.add_zero,
          pow_succ, littleEndianValue] at hbit induction ⊢ <;>
        omega
  | case3 carry second seconds induction =>
      have hbit :=
        binarySumBit_balance carry false second
      simp only [binarySumBits_nil_cons,
        littleEndianValue, List.length_cons]
      cases hfinal :
          binaryCarryOut
            (binaryCarryStep carry false second)
            [] seconds <;>
        simp only [hfinal, Bool.toNat_false,
          Bool.toNat_true, Nat.mul_zero,
          Nat.mul_one, Nat.add_zero,
          pow_succ, littleEndianValue] at hbit induction ⊢ <;>
        omega
  | case4 carry first firsts second seconds induction =>
      have hbit :=
        binarySumBit_balance carry first second
      simp only [binarySumBits_cons_cons,
        littleEndianValue, List.length_cons]
      cases hfinal :
          binaryCarryOut
            (binaryCarryStep carry first second)
            firsts seconds <;>
        simp only [hfinal, Bool.toNat_false,
          Bool.toNat_true, Nat.mul_zero,
          Nat.mul_one, Nat.add_zero,
          pow_succ] at hbit induction ⊢ <;>
        omega

/-- Canonical finite-word implementation of binary addition.  A final carry
is appended as a new active most-significant bit; without one, only
non-significant high zero bits are removed. -/
def binarySumWords
    (carry : Bool)
    (first second : List Bool) : List Bool :=
  let digits := binarySumBits carry first second
  match binaryCarryOut carry first second with
  | true => digits ++ [true]
  | false => canonicalLittleEndian digits

/-- The canonical sum word represents exactly the sum of the two raw word
values and the incoming carry. -/
theorem binarySumWords_eq_encode
    (carry : Bool)
    (first second : List Bool) :
    binarySumWords carry first second =
      natBitEncoding.encode
        (littleEndianValue first +
          littleEndianValue second +
          carry.toNat) := by
  cases hfinal :
      binaryCarryOut carry first second with
  | false =>
      rw [binarySumWords, hfinal,
        canonicalLittleEndian_eq_encode]
      have balance :=
        binarySumBits_balance carry first second
      rw [hfinal] at balance
      simp only [Bool.toNat_false, Nat.mul_zero,
        Nat.add_zero] at balance
      exact congrArg natBitEncoding.encode balance
  | true =>
      rw [binarySumWords, hfinal,
        ← canonicalLittleEndian_append_true,
        canonicalLittleEndian_eq_encode,
        littleEndianValue_append]
      have balance :=
        binarySumBits_balance carry first second
      rw [hfinal] at balance
      simp only [Bool.toNat_true, Nat.mul_one] at balance
      exact
        congrArg natBitEncoding.encode
          (by simpa [littleEndianValue] using balance)

/-- On canonical natural words, the bit-level construction implements
addition with an optional incoming unit carry. -/
theorem binarySumWords_encodeNat
    (carry : Bool)
    (first second : ℕ) :
    binarySumWords carry
        (natBitEncoding.encode first)
        (natBitEncoding.encode second) =
      natBitEncoding.encode
        (first + second + carry.toNat) := by
  rw [binarySumWords_eq_encode,
    littleEndianValue_encodeNat,
    littleEndianValue_encodeNat]

/-- The raw digit scan emits exactly one bit per occupied padded column. -/
theorem binarySumBits_length_eq
    (carry : Bool)
    (first second : List Bool) :
    (binarySumBits carry first second).length =
      max first.length second.length := by
  induction first generalizing carry second with
  | nil =>
      induction second generalizing carry with
      | nil =>
          simp
      | cons second seconds induction =>
          simp only [binarySumBits_nil_cons,
            List.length_cons, List.length_nil,
            Nat.zero_max]
          rw [induction]
          simp
  | cons first firsts induction =>
      cases second with
      | nil =>
          simp only [binarySumBits_cons_nil,
            List.length_cons, List.length_nil,
            Nat.max_zero]
          rw [induction]
          simp
      | cons second seconds =>
          simp only [binarySumBits_cons_cons,
            List.length_cons, Nat.succ_max_succ]
          rw [induction]

/-- Canonical sum output has at most one bit beyond the longer input word. -/
theorem binarySumWords_length_le
    (carry : Bool)
    (first second : List Bool) :
    (binarySumWords carry first second).length ≤
      max first.length second.length + 1 := by
  cases hfinal :
      binaryCarryOut carry first second with
  | true =>
      simp [binarySumWords, hfinal,
        binarySumBits_length_eq]
  | false =>
      rw [binarySumWords, hfinal]
      exact
        (canonicalLittleEndian_length_le _).trans
          (by
            rw [binarySumBits_length_eq]
            omega)

end Undec.Core.Holant
