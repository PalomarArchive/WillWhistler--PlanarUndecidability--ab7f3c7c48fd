module

public import Undec.Core.Holant.Core.FiniteTensor
public import Mathlib.Computability.Encoding
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Num.Lemmas

/-!
# Basic bit encodings

The common bit-encoding and encoded-size interface, together with the first
canonical finite-domain encoding.

These definitions provide input and output lengths for later standard-machine
complexity theorems. They do not yet define encodings of complete instances or
diagrams.
-/

@[expose] public section

namespace Undec.Core.Holant

/-- An encoding into finite Boolean strings. -/
abbrev BitEncoding (α : Type*) :=
  Computability.Encoding α Bool

namespace BitEncoding

/-- The bit length of an encoded value. -/
def size {α : Type*} (encoding : BitEncoding α) (value : α) : ℕ :=
  (encoding.encode value).length

end BitEncoding

/-- The canonical one-bit encoding of a Boolean value. -/
def boolBitEncoding : BitEncoding Bool :=
  Computability.encodingBoolBool

@[simp]
theorem boolBitEncoding_encode (value : Bool) :
    boolBitEncoding.encode value = [value] :=
  rfl

@[simp]
theorem boolBitEncoding_size (value : Bool) :
    boolBitEncoding.size value = 1 :=
  rfl

/-- A bitstring encodes as itself.  This is the canonical representation
used when an algorithm's semantic input or output is already a raw word. -/
def bitstringEncoding : BitEncoding (List Bool) :=
  Computability.encodingList Bool

@[simp]
theorem bitstringEncoding_encode (bits : List Bool) :
    bitstringEncoding.encode bits = bits :=
  rfl

@[simp]
theorem bitstringEncoding_size (bits : List Bool) :
    bitstringEncoding.size bits = bits.length :=
  rfl

/-- Mathlib's canonical binary Boolean-string encoding of natural
numbers. -/
def natBitEncoding : BitEncoding ℕ :=
  Computability.encodingNatBool

@[simp]
theorem natBitEncoding_encode (value : ℕ) :
    natBitEncoding.encode value = Computability.encodeNat value :=
  rfl

@[simp]
theorem natBitEncoding_size (value : ℕ) :
    natBitEncoding.size value =
      (Computability.encodeNat value).length :=
  rfl

private theorem encodePosNum_length (value : PosNum) :
    (Computability.encodePosNum value).length =
      PosNum.natSize value := by
  induction value with
  | one =>
      rfl
  | bit0 value induction =>
      simp [Computability.encodePosNum, PosNum.natSize, induction]
  | bit1 value induction =>
      simp [Computability.encodePosNum, PosNum.natSize, induction]

private theorem encodeNum_length (value : Num) :
    (Computability.encodeNum value).length =
      Num.natSize value := by
  cases value with
  | zero =>
      rfl
  | pos value =>
      exact encodePosNum_length value

/-- Mathlib's canonical natural encoding has exactly the ordinary binary
size of the represented number. -/
theorem natBitEncoding_size_eq_natSize (value : ℕ) :
    natBitEncoding.size value = Nat.size value := by
  rw [natBitEncoding_size]
  change
    (Computability.encodeNum (value : Num)).length =
      Nat.size value
  rw [encodeNum_length, Num.natSize_to_nat]
  simp

/-- The canonical natural-number encoding is monotone in the represented
value. -/
theorem natBitEncoding_size_mono
    {first second : ℕ} (hle : first ≤ second) :
    natBitEncoding.size first ≤
      natBitEncoding.size second := by
  simp only [natBitEncoding_size_eq_natSize]
  exact Nat.size_le_size hle

/-- Incrementing a natural increases its canonical binary length by at most
one bit. -/
theorem natBitEncoding_size_succ_le (value : ℕ) :
    natBitEncoding.size (value + 1) ≤
      natBitEncoding.size value + 1 := by
  simp only [natBitEncoding_size_eq_natSize]
  apply Nat.size_le.mpr
  have hvalue :
      value < 2 ^ Nat.size value :=
    Nat.lt_size_self value
  calc
    value + 1 ≤ 2 ^ Nat.size value := by
      omega
    _ < 2 ^ (Nat.size value + 1) := by
      apply Nat.pow_lt_pow_right (by omega)
      omega

/-- The binary length of a sum is at most the sum of the two binary
lengths plus one carry bit. -/
theorem natBitEncoding_size_add_le
    (left right : ℕ) :
    natBitEncoding.size (left + right) ≤
      natBitEncoding.size left +
        natBitEncoding.size right + 1 := by
  simp only [natBitEncoding_size_eq_natSize]
  apply Nat.size_le.mpr
  have hleft :
      left <
        2 ^ (Nat.size left + Nat.size right) := by
    exact
      (Nat.lt_size_self left).trans_le
        (Nat.pow_le_pow_right
          (by omega : 0 < 2)
          (by omega : Nat.size left ≤
            Nat.size left + Nat.size right))
  have hright :
      right <
        2 ^ (Nat.size left + Nat.size right) := by
    exact
      (Nat.lt_size_self right).trans_le
        (Nat.pow_le_pow_right
          (by omega : 0 < 2)
          (by omega : Nat.size right ≤
            Nat.size left + Nat.size right))
  calc
    left + right <
        2 ^ (Nat.size left + Nat.size right) +
          2 ^ (Nat.size left + Nat.size right) :=
      Nat.add_lt_add hleft hright
    _ =
        2 ^
          (Nat.size left + Nat.size right + 1) := by
      rw [pow_succ]
      omega

/-- The binary length of a product is at most the sum of the two binary
lengths. -/
theorem natBitEncoding_size_mul_le
    (left right : ℕ) :
    natBitEncoding.size (left * right) ≤
      natBitEncoding.size left +
        natBitEncoding.size right := by
  simp only [natBitEncoding_size_eq_natSize]
  apply Nat.size_le.mpr
  calc
    left * right <
        2 ^ Nat.size left *
          2 ^ Nat.size right :=
      Nat.mul_lt_mul_of_lt_of_le
        (Nat.lt_size_self left)
        (Nat.le_of_lt (Nat.lt_size_self right))
        (Nat.pow_pos (by omega))
    _ = 2 ^ (Nat.size left + Nat.size right) := by
      rw [pow_add]

/-- The binary size of a natural power grows at most linearly in the
exponent and the binary size of its base. -/
theorem natSize_pow_le (base exponent : ℕ) :
    Nat.size (base ^ exponent) ≤
      exponent * Nat.size base + 1 := by
  apply Nat.size_le.mpr
  have hbase :
      base ≤ 2 ^ Nat.size base :=
    Nat.le_of_lt (Nat.lt_size_self base)
  calc
    base ^ exponent ≤
        (2 ^ Nat.size base) ^ exponent :=
      Nat.pow_le_pow_left hbase exponent
    _ = 2 ^ (Nat.size base * exponent) := by
      rw [pow_mul]
    _ < 2 ^ (exponent * Nat.size base + 1) := by
      apply Nat.pow_lt_pow_right (by omega)
      rw [Nat.mul_comm (Nat.size base) exponent]
      omega

/-- The same power-size bound stated directly for the canonical natural
bit encoding. -/
theorem natBitEncoding_size_pow_le (base exponent : ℕ) :
    natBitEncoding.size (base ^ exponent) ≤
      exponent * Nat.size base + 1 := by
  rw [natBitEncoding_size_eq_natSize]
  exact natSize_pow_le base exponent

/-- Binary size is bounded by the represented natural itself. -/
theorem natSize_le_self (value : ℕ) :
    Nat.size value ≤ value :=
  Nat.size_le.mpr value.lt_two_pow_self

/-- Encode an element of `Fin n` using mathlib's binary natural-number
encoding of its value. -/
def finBitEncoding (n : ℕ) : BitEncoding (Fin n) where
  encode value := Computability.encodeNat value.val
  decode bits :=
    let value := Computability.decodeNat bits
    if h : value < n then some ⟨value, h⟩ else none
  decode_encode value := by
    simp [value.isLt]

@[simp]
theorem finBitEncoding_encode (n : ℕ) (value : Fin n) :
    (finBitEncoding n).encode value = Computability.encodeNat value.val :=
  rfl

@[simp]
theorem finBitEncoding_size (n : ℕ) (value : Fin n) :
    (finBitEncoding n).size value =
      (Computability.encodeNat value.val).length :=
  rfl

end Undec.Core.Holant
