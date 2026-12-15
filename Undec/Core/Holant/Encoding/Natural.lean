module

public import Undec.Core.Holant.Encoding.Basic
public import Mathlib.Data.Bool.Basic
public import Mathlib.Data.Nat.Bits

/-!
# Structural laws of the canonical binary natural encoding

Mathlib's canonical natural-number words are little-endian: the head is the
least significant bit, zero is the empty word, and every positive word ends
in `true`.  This module exposes only the representation equations needed by
Undec.Core.Holant machines.  Downstream runtime proofs should use these lemmas rather
than unfold `PosNum` and `Num`.
-/

@[expose] public section

namespace Undec.Core.Holant

private theorem encodeNum_bit1
    (value : Num) :
    Computability.encodeNum value.bit1 =
      true :: Computability.encodeNum value := by
  cases value <;> rfl

private theorem encodeNum_div2
    (value : Num) :
    Computability.encodeNum value.div2 =
      (Computability.encodeNum value).tail := by
  cases value with
  | zero =>
      rfl
  | pos value =>
      cases value <;> rfl

private theorem num_div2_toNat
    (value : Num) :
    (value.div2 : ℕ) = (value : ℕ) / 2 := by
  cases value with
  | zero =>
      rfl
  | pos value =>
      cases value with
      | one =>
          rfl
      | bit0 value =>
          simp [Num.div2, PosNum.cast_bit0]
          omega
      | bit1 value =>
          simp [Num.div2, PosNum.cast_bit1]
          omega

private theorem natCast_two_mul_add_one
    (value : ℕ) :
    ((2 * value + 1 : ℕ) : Num) =
      (value : Num).bit1 := by
  change
    Num.ofNat' (2 * value + 1) =
      (Num.ofNat' value).bit1
  simpa [Nat.bit_true, two_mul] using
    (Num.ofNat'_bit true value)

private theorem natCast_div_two
    (value : ℕ) :
    ((value / 2 : ℕ) : Num) =
      (value : Num).div2 := by
  apply Num.to_nat_inj.mp
  rw [num_div2_toNat]
  simp

/-- Encoding `2n+1` prepends one active least-significant bit. -/
@[simp]
theorem natBitEncoding_encode_two_mul_add_one
    (value : ℕ) :
    natBitEncoding.encode (2 * value + 1) =
      true :: natBitEncoding.encode value := by
  change
    Computability.encodeNum
        ((2 * value + 1 : ℕ) : Num) =
      true ::
        Computability.encodeNum (value : Num)
  rw [natCast_two_mul_add_one,
    encodeNum_bit1]

/-- Dividing by two deletes the least-significant encoded bit. -/
@[simp]
theorem natBitEncoding_encode_div_two
    (value : ℕ) :
    natBitEncoding.encode (value / 2) =
      (natBitEncoding.encode value).tail := by
  change
    Computability.encodeNum
        ((value / 2 : ℕ) : Num) =
      (Computability.encodeNum
        (value : Num)).tail
  rw [natCast_div_two, encodeNum_div2]

/-- The least-significant encoded bit, defaulting to `false` for zero, is
exactly the natural's parity bit. -/
@[simp]
theorem natBitEncoding_head_eq_mod_two
    (value : ℕ) :
    (natBitEncoding.encode value).head?.getD false =
      decide (value % 2 = 1) := by
  change
    (Computability.encodeNum (value : Num)).head?.getD
        false =
      decide (value % 2 = 1)
  have representation :
      ((value : Num) : ℕ) = value :=
    Num.to_of_nat value
  generalize hnum : (value : Num) = encoded
  have hvalue :
      (encoded : ℕ) = value := by
    rw [← hnum]
    exact representation
  cases encoded with
  | zero =>
      simp only [Computability.encodeNum,
        List.head?_nil, Option.getD_none]
      have : value = 0 := by
        simpa using hvalue.symm
      subst value
      decide
  | pos encoded =>
      cases encoded with
      | one =>
          simp only [Computability.encodeNum,
            Computability.encodePosNum,
            List.head?_cons, Option.getD_some]
          have : value = 1 := by
            simpa using hvalue.symm
          subst value
          decide
      | bit0 encoded =>
          simp only [Computability.encodeNum,
            Computability.encodePosNum,
            List.head?_cons, Option.getD_some]
          have heven :
              value % 2 = 0 := by
            rw [← hvalue]
            simp [PosNum.cast_bit0]
            omega
          simp [heven]
      | bit1 encoded =>
          simp only [Computability.encodeNum,
            Computability.encodePosNum,
            List.head?_cons, Option.getD_some]
          have hodd :
              value % 2 = 1 := by
            rw [← hvalue]
            simp [PosNum.cast_bit1]
            omega
          simp [hodd]

/-! ## Canonicality of the little-endian representation -/

private theorem encodePosNum_eq_bits
    (value : PosNum) :
    Computability.encodePosNum value =
      Nat.bits (value : ℕ) := by
  induction value with
  | one =>
      rfl
  | bit0 value induction =>
      rw [Computability.encodePosNum,
        PosNum.cast_bit0]
      have hpositive :
          (value : ℕ) ≠ 0 :=
        Nat.ne_of_gt (PosNum.to_nat_pos value)
      rw [show
          (value : ℕ) + value =
            2 * (value : ℕ) by omega,
        Nat.bit0_bits _ hpositive,
        induction]
  | bit1 value induction =>
      rw [Computability.encodePosNum,
        PosNum.cast_bit1]
      rw [show
          (value : ℕ) + value + 1 =
            2 * (value : ℕ) + 1 by omega,
        Nat.bit1_bits,
        induction]

private theorem encodeNum_eq_bits
    (value : Num) :
    Computability.encodeNum value =
      Nat.bits (value : ℕ) := by
  cases value with
  | zero =>
      rfl
  | pos value =>
      exact encodePosNum_eq_bits value

/-- The canonical natural encoding is exactly `Nat.bits`; this public bridge
allows standard binary-representation lemmas to be used without unfolding
`Num` internals downstream. -/
theorem natBitEncoding_encode_eq_bits
    (value : ℕ) :
    natBitEncoding.encode value =
      Nat.bits value := by
  change
    Computability.encodeNum (value : Num) =
      Nat.bits value
  rw [encodeNum_eq_bits, Num.to_of_nat]

/-- Zero is the unique natural with an empty canonical binary word. -/
@[simp]
theorem natBitEncoding_encode_eq_nil_iff
    (value : ℕ) :
    natBitEncoding.encode value = [] ↔
      value = 0 := by
  constructor
  · intro hencode
    apply natBitEncoding.encode_injective
    rw [show natBitEncoding.encode 0 = [] from rfl]
    exact hencode
  · rintro rfl
    rfl

/-- Encoding a nonzero even natural prepends one inactive
least-significant bit. -/
theorem natBitEncoding_encode_two_mul
    (value : ℕ) :
    natBitEncoding.encode (2 * value) =
      if value = 0 then
        []
      else
        false :: natBitEncoding.encode value := by
  by_cases hzero : value = 0
  · subst value
    rfl
  · rw [natBitEncoding_encode_eq_bits,
      Nat.bit0_bits value hzero,
      ← natBitEncoding_encode_eq_bits]
    simp [hzero]

/-- Remove only non-significant zero bits at the most-significant end of a
little-endian word. -/
def canonicalLittleEndian : List Bool → List Bool
  | [] => []
  | false :: bits =>
      match canonicalLittleEndian bits with
      | [] => []
      | bit :: canonical =>
          false :: bit :: canonical
  | true :: bits =>
      true :: canonicalLittleEndian bits

/-- Appending an active most-significant bit makes the entire word
canonical. -/
@[simp]
theorem canonicalLittleEndian_append_true
    (bits : List Bool) :
    canonicalLittleEndian (bits ++ [true]) =
      bits ++ [true] := by
  induction bits with
  | nil =>
      rfl
  | cons bit bits induction =>
      cases bit with
      | false =>
          simp only [List.cons_append,
            canonicalLittleEndian]
          rw [induction]
          cases bits <;> rfl
      | true =>
          simp [canonicalLittleEndian, induction]

/-- Appending an inactive most-significant bit does not change the
canonical word. -/
@[simp]
theorem canonicalLittleEndian_append_false
    (bits : List Bool) :
    canonicalLittleEndian (bits ++ [false]) =
      canonicalLittleEndian bits := by
  induction bits with
  | nil =>
      rfl
  | cons bit bits induction =>
      cases bit <;>
        simp [canonicalLittleEndian, induction]

/-! ## Arithmetic meaning of little-endian words -/

/-- Natural value of an arbitrary little-endian Boolean word.  Canonical
natural encodings are a special case, but the definition is also useful for
machine invariants over partially consumed words. -/
def littleEndianValue : List Bool → ℕ
  | [] => 0
  | bit :: bits =>
      bit.toNat + 2 * littleEndianValue bits

private theorem littleEndianValue_encodePosNum
    (value : PosNum) :
    littleEndianValue
        (Computability.encodePosNum value) =
      (value : ℕ) := by
  induction value with
  | one =>
      rfl
  | bit0 value induction =>
      simp [Computability.encodePosNum,
        littleEndianValue, induction,
        PosNum.cast_bit0]
      omega
  | bit1 value induction =>
      simp [Computability.encodePosNum,
        littleEndianValue, induction,
        PosNum.cast_bit1]
      omega

private theorem littleEndianValue_encodeNum
    (value : Num) :
    littleEndianValue
        (Computability.encodeNum value) =
      (value : ℕ) := by
  cases value with
  | zero =>
      rfl
  | pos value =>
      exact littleEndianValue_encodePosNum value

/-- The arithmetic value of a canonical natural word is the represented
natural. -/
@[simp]
theorem littleEndianValue_encodeNat
    (value : ℕ) :
    littleEndianValue
        (natBitEncoding.encode value) =
      value := by
  change
    littleEndianValue
        (Computability.encodeNum (value : Num)) =
      value
  rw [littleEndianValue_encodeNum,
    Num.to_of_nat]

/-- Canonicalising an arbitrary little-endian word gives exactly the
canonical encoding of its represented natural value. -/
theorem canonicalLittleEndian_eq_encode
    (bits : List Bool) :
    canonicalLittleEndian bits =
      natBitEncoding.encode
        (littleEndianValue bits) := by
  induction bits with
  | nil =>
      rfl
  | cons bit bits induction =>
      cases bit with
      | false =>
          simp only [canonicalLittleEndian,
            littleEndianValue, Bool.toNat_false,
            Nat.zero_add]
          rw [induction]
          by_cases hzero :
              littleEndianValue bits = 0
          · rw [hzero]
            rfl
          · rw [natBitEncoding_encode_two_mul]
            simp only [ite_eq_right hzero]
            cases hword :
                natBitEncoding.encode
                  (littleEndianValue bits) with
            | nil =>
                exact False.elim
                  (hzero
                    ((natBitEncoding_encode_eq_nil_iff
                        (littleEndianValue bits)).mp
                      hword))
            | cons head tail =>
                rfl
      | true =>
          simp only [canonicalLittleEndian,
            littleEndianValue, Bool.toNat_true,
            induction]
          rw [show
              1 + 2 * littleEndianValue bits =
                2 * littleEndianValue bits + 1 by
              omega,
            natBitEncoding_encode_two_mul_add_one]

/-- Canonicalisation never increases word length. -/
theorem canonicalLittleEndian_length_le
    (bits : List Bool) :
    (canonicalLittleEndian bits).length ≤
      bits.length := by
  induction bits with
  | nil =>
      rfl
  | cons bit bits induction =>
      cases bit with
      | false =>
          simp only [canonicalLittleEndian]
          cases hcanonical :
              canonicalLittleEndian bits with
          | nil =>
              simp
          | cons head tail =>
              rw [hcanonical] at induction
              simp only [List.length_cons] at induction ⊢
              omega
      | true =>
          simp only [canonicalLittleEndian,
            List.length_cons]
          omega

/-- One binary subtraction borrow step.  The result is active exactly when
the current first bit cannot cover the current second bit and incoming
borrow. -/
def binaryBorrowStep
    (borrow first second : Bool) : Bool :=
  decide
    (first.toNat <
      second.toNat + borrow.toNat)

/-- Output bit of one binary subtraction column.  Modulo two, subtraction
and addition have the same parity. -/
def binaryDifferenceBit
    (borrow first second : Bool) : Bool :=
  decide
    ((first.toNat + second.toNat +
        borrow.toNat) % 2 = 1)

/-- One subtraction column balances its input bits, output bit, and outgoing
borrow exactly. -/
theorem binaryDifferenceBit_balance
    (borrow first second : Bool) :
    (binaryDifferenceBit
          borrow first second).toNat +
        second.toNat + borrow.toNat =
      first.toNat +
        2 *
          (binaryBorrowStep
            borrow first second).toNat := by
  cases borrow <;>
    cases first <;>
    cases second <;>
    decide

/-- Final borrow after subtracting two finite little-endian words, padding
the shorter word with zero bits. -/
def binaryBorrowOut :
    Bool → List Bool → List Bool → Bool
  | borrow, [], [] => borrow
  | borrow, first :: firsts, [] =>
      binaryBorrowOut
        (binaryBorrowStep borrow first false)
        firsts []
  | borrow, [], second :: seconds =>
      binaryBorrowOut
        (binaryBorrowStep borrow false second)
        [] seconds
  | borrow, first :: firsts, second :: seconds =>
      binaryBorrowOut
        (binaryBorrowStep borrow first second)
        firsts seconds
termination_by
  _ first second =>
    first.length + second.length

/-- Raw little-endian difference bits produced by the same padded column
scan as `binaryBorrowOut`.  These bits may have non-significant high zeros;
when the final borrow is active they represent the wrapped finite-width
difference and must not be exposed as a natural subtraction result. -/
def binaryDifferenceBits :
    Bool → List Bool → List Bool → List Bool
  | _, [], [] => []
  | borrow, first :: firsts, [] =>
      binaryDifferenceBit borrow first false ::
        binaryDifferenceBits
          (binaryBorrowStep borrow first false)
          firsts []
  | borrow, [], second :: seconds =>
      binaryDifferenceBit borrow false second ::
        binaryDifferenceBits
          (binaryBorrowStep borrow false second)
          [] seconds
  | borrow, first :: firsts, second :: seconds =>
      binaryDifferenceBit borrow first second ::
        binaryDifferenceBits
          (binaryBorrowStep borrow first second)
          firsts seconds
termination_by
  _ first second =>
    first.length + second.length

@[simp]
theorem binaryDifferenceBits_nil_nil
    (borrow : Bool) :
    binaryDifferenceBits borrow [] [] = [] := by
  rw [binaryDifferenceBits.eq_def]

@[simp]
theorem binaryDifferenceBits_cons_nil
    (borrow first : Bool)
    (firsts : List Bool) :
    binaryDifferenceBits borrow (first :: firsts) [] =
      binaryDifferenceBit borrow first false ::
        binaryDifferenceBits
          (binaryBorrowStep borrow first false)
          firsts [] := by
  rw [binaryDifferenceBits.eq_def]

@[simp]
theorem binaryDifferenceBits_nil_cons
    (borrow second : Bool)
    (seconds : List Bool) :
    binaryDifferenceBits borrow [] (second :: seconds) =
      binaryDifferenceBit borrow false second ::
        binaryDifferenceBits
          (binaryBorrowStep borrow false second)
          [] seconds := by
  rw [binaryDifferenceBits.eq_def]

@[simp]
theorem binaryDifferenceBits_cons_cons
    (borrow first second : Bool)
    (firsts seconds : List Bool) :
    binaryDifferenceBits
        borrow (first :: firsts) (second :: seconds) =
      binaryDifferenceBit borrow first second ::
        binaryDifferenceBits
          (binaryBorrowStep borrow first second)
          firsts seconds := by
  rw [binaryDifferenceBits.eq_def]

/-- Arithmetic recurrence underlying one borrow transition. -/
theorem binaryBorrowStep_lt_iff
    (borrow first second : Bool)
    (firstTail secondTail : ℕ) :
    firstTail <
        secondTail +
          (binaryBorrowStep
            borrow first second).toNat ↔
      first.toNat + 2 * firstTail <
        second.toNat + 2 * secondTail +
          borrow.toNat := by
  cases borrow <;>
    cases first <;>
    cases second <;>
    simp [binaryBorrowStep] <;>
    omega

/-- Final borrow is exactly comparison of the represented word values,
including a possible incoming unit borrow. -/
theorem binaryBorrowOut_eq_decide
    (borrow : Bool)
    (first second : List Bool) :
    binaryBorrowOut borrow first second =
      decide
        (littleEndianValue first <
          littleEndianValue second +
            borrow.toNat) := by
  cases first with
  | nil =>
      cases second with
      | nil =>
          rw [binaryBorrowOut]
          cases borrow <;> decide
      | cons second seconds =>
          rw [binaryBorrowOut,
            binaryBorrowOut_eq_decide]
          apply Bool.decide_congr
          simpa [littleEndianValue] using
            binaryBorrowStep_lt_iff
              borrow false second
              0 (littleEndianValue seconds)
  | cons first firsts =>
      cases second with
      | nil =>
          rw [binaryBorrowOut,
            binaryBorrowOut_eq_decide]
          apply Bool.decide_congr
          simpa [littleEndianValue] using
            binaryBorrowStep_lt_iff
              borrow first false
              (littleEndianValue firsts) 0
      | cons second seconds =>
          rw [binaryBorrowOut,
            binaryBorrowOut_eq_decide]
          apply Bool.decide_congr
          simpa [littleEndianValue] using
            binaryBorrowStep_lt_iff
              borrow first second
              (littleEndianValue firsts)
              (littleEndianValue seconds)
termination_by
  first.length + second.length

/-- With no incoming borrow, the final bit decides strict comparison. -/
theorem binaryBorrowOut_false_eq_decide_lt
    (first second : List Bool) :
    binaryBorrowOut false first second =
      decide
        (littleEndianValue first <
          littleEndianValue second) := by
  simpa using
    binaryBorrowOut_eq_decide false first second

/-- Exact arithmetic invariant for the raw subtraction digits.  An active
final borrow contributes one power of two beyond the produced word. -/
theorem binaryDifferenceBits_balance
    (borrow : Bool)
    (first second : List Bool) :
    littleEndianValue
          (binaryDifferenceBits borrow first second) +
        littleEndianValue second + borrow.toNat =
      littleEndianValue first +
        2 ^
            (binaryDifferenceBits
              borrow first second).length *
          (binaryBorrowOut
            borrow first second).toNat := by
  fun_induction binaryBorrowOut borrow first second with
  | case1 borrow =>
      cases borrow <;>
        simp [binaryDifferenceBits_nil_nil,
          littleEndianValue]
  | case2 borrow first firsts induction =>
      have hbit :=
        binaryDifferenceBit_balance
          borrow first false
      simp only [binaryDifferenceBits_cons_nil,
        littleEndianValue, List.length_cons]
      cases hfinal :
          binaryBorrowOut
            (binaryBorrowStep borrow first false)
            firsts [] <;>
        simp only [hfinal, Bool.toNat_false,
          Bool.toNat_true, Nat.mul_zero,
          Nat.mul_one, Nat.add_zero,
          pow_succ, littleEndianValue] at hbit induction ⊢ <;>
        omega
  | case3 borrow second seconds induction =>
      have hbit :=
        binaryDifferenceBit_balance
          borrow false second
      simp only [binaryDifferenceBits_nil_cons,
        littleEndianValue, List.length_cons]
      cases hfinal :
          binaryBorrowOut
            (binaryBorrowStep borrow false second)
            [] seconds <;>
        simp only [hfinal, Bool.toNat_false,
          Bool.toNat_true, Nat.mul_zero,
          Nat.mul_one, Nat.add_zero,
          pow_succ, littleEndianValue] at hbit induction ⊢ <;>
        omega
  | case4 borrow first firsts second seconds induction =>
      have hbit :=
        binaryDifferenceBit_balance
          borrow first second
      simp only [binaryDifferenceBits_cons_cons,
        littleEndianValue, List.length_cons]
      cases hfinal :
          binaryBorrowOut
            (binaryBorrowStep borrow first second)
            firsts seconds <;>
        simp only [hfinal, Bool.toNat_false,
          Bool.toNat_true, Nat.mul_zero,
          Nat.mul_one, Nat.add_zero,
          pow_succ] at hbit induction ⊢ <;>
        omega

/-- Canonical finite-word implementation of truncated subtraction.  Wrapped
digits are discarded on underflow; otherwise only non-significant high zero
bits are removed. -/
def binaryTruncatedDifferenceBits
    (borrow : Bool)
    (first second : List Bool) : List Bool :=
  match binaryBorrowOut borrow first second with
  | true => []
  | false =>
      canonicalLittleEndian
        (binaryDifferenceBits borrow first second)

/-- With no final underflow, the raw output digits represent ordinary
natural subtraction. -/
theorem littleEndianValue_binaryDifferenceBits_of_noBorrow
    (borrow : Bool)
    (first second : List Bool)
    (hborrow :
      binaryBorrowOut borrow first second = false) :
    littleEndianValue
        (binaryDifferenceBits borrow first second) =
      littleEndianValue first -
        (littleEndianValue second + borrow.toNat) := by
  have balance :=
    binaryDifferenceBits_balance
      borrow first second
  rw [hborrow] at balance
  simp only [Bool.toNat_false, Nat.mul_zero,
    Nat.add_zero] at balance
  omega

/-- The canonical truncated-difference word is exactly the canonical
encoding of subtraction of the represented values. -/
theorem binaryTruncatedDifferenceBits_eq_encode
    (borrow : Bool)
    (first second : List Bool) :
    binaryTruncatedDifferenceBits borrow first second =
      natBitEncoding.encode
        (littleEndianValue first -
          (littleEndianValue second + borrow.toNat)) := by
  cases hfinal :
      binaryBorrowOut borrow first second with
  | false =>
      rw [binaryTruncatedDifferenceBits, hfinal,
        canonicalLittleEndian_eq_encode,
        littleEndianValue_binaryDifferenceBits_of_noBorrow
          borrow first second hfinal]
  | true =>
      have comparison :=
        binaryBorrowOut_eq_decide
          borrow first second
      rw [hfinal] at comparison
      have hlt :
          littleEndianValue first <
            littleEndianValue second + borrow.toNat :=
        of_decide_eq_true comparison.symm
      have hzero :
          littleEndianValue first -
              (littleEndianValue second + borrow.toNat) =
            0 :=
        Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
      rw [binaryTruncatedDifferenceBits, hfinal,
        hzero]
      rfl

/-- On canonical natural words, the bit-level construction implements
subtraction with an optional incoming unit borrow. -/
theorem binaryTruncatedDifferenceBits_encodeNat
    (borrow : Bool)
    (first second : ℕ) :
    binaryTruncatedDifferenceBits borrow
        (natBitEncoding.encode first)
        (natBitEncoding.encode second) =
      natBitEncoding.encode
        (first - (second + borrow.toNat)) := by
  rw [binaryTruncatedDifferenceBits_eq_encode,
    littleEndianValue_encodeNat,
    littleEndianValue_encodeNat]

/-- The no-borrow specialisation implements ordinary truncated natural
subtraction. -/
theorem binaryTruncatedDifferenceBits_encodeNat_sub
    (first second : ℕ) :
    binaryTruncatedDifferenceBits false
        (natBitEncoding.encode first)
        (natBitEncoding.encode second) =
      natBitEncoding.encode (first - second) := by
  simpa using
    binaryTruncatedDifferenceBits_encodeNat
      false first second

/-- Starting with one incoming borrow implements `first - (second + 1)`. -/
theorem binaryTruncatedDifferenceBits_encodeNat_sub_succ
    (first second : ℕ) :
    binaryTruncatedDifferenceBits true
        (natBitEncoding.encode first)
        (natBitEncoding.encode second) =
      natBitEncoding.encode
        (first - (second + 1)) := by
  simpa using
    binaryTruncatedDifferenceBits_encodeNat
      true first second

/-- The raw subtraction scan emits at most one bit per input column. -/
theorem binaryDifferenceBits_length_le
    (borrow : Bool)
    (first second : List Bool) :
    (binaryDifferenceBits borrow first second).length ≤
      first.length + second.length := by
  induction first generalizing borrow second with
  | nil =>
      induction second generalizing borrow with
      | nil =>
          simp
      | cons second seconds induction =>
          have tail :=
            induction
              (binaryBorrowStep borrow false second)
          simp only [binaryDifferenceBits_nil_cons,
            List.length_cons, List.length_nil,
            Nat.zero_add] at tail ⊢
          omega
  | cons first firsts induction =>
      cases second with
      | nil =>
          have tail :=
            induction
              (binaryBorrowStep borrow first false) []
          simp only [binaryDifferenceBits_cons_nil,
            List.length_cons, List.length_nil,
            Nat.add_zero] at tail ⊢
          omega
      | cons second seconds =>
          have tail :=
            induction
              (binaryBorrowStep borrow first second)
              seconds
          simp only [binaryDifferenceBits_cons_cons,
            List.length_cons] at tail ⊢
          omega

/-- Canonical truncated subtraction output is bounded by the combined input
word lengths. -/
theorem binaryTruncatedDifferenceBits_length_le
    (borrow : Bool)
    (first second : List Bool) :
    (binaryTruncatedDifferenceBits
        borrow first second).length ≤
      first.length + second.length := by
  cases hfinal :
      binaryBorrowOut borrow first second with
  | true =>
      simp [binaryTruncatedDifferenceBits, hfinal]
  | false =>
      rw [binaryTruncatedDifferenceBits, hfinal]
      exact
        (canonicalLittleEndian_length_le _).trans
          (binaryDifferenceBits_length_le
            borrow first second)

end Undec.Core.Holant
