module

public import Undec.Core.Holant.Bridge.ChallengeEncoding
public import Undec.Core.Holant.Encoding.Rational
public import Undec.Core.Holant.Encoding.List
public import Undec.Core.Holant.Encoding.FinitePi
public import Undec.Core.Holant.Bridge.ChallengeFramedEncoding
public import Undec.Core.Holant.Complexity.SizeRelation
public import Undec.Core.Holant.Statement.FieldArithmeticProgram

/-!
# Arithmetic encoding lengths at the statement boundary

The statement represents signed integers by a sign and the binary absolute
value. The integrated Boolean integer encoder uses the `Int.negSucc`
constructor payload, so negative integers can differ by one bit. Rational
encodings also have different framing. These inequalities compare actual
serialized lengths; they do not claim a machine conversion.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement

/-- The integrated integer code never exceeds the statement's integer
word length. -/
theorem intBitEncoding_size_le_encodeInt_length (value : ℤ) :
    intBitEncoding.size value ≤ (encodeInt value).length := by
  cases value with
  | ofNat n =>
      rw [encodeInt_length,
        encodeNat_length_eq_natBitEncoding_size]
      change (Computability.encodeNat n).length + 1 ≤
        1 + (Computability.encodeNat n).length
      omega
  | negSucc n =>
      rw [encodeInt_length,
        encodeNat_length_eq_natBitEncoding_size]
      change (Computability.encodeNat n).length + 1 ≤
        1 + (Computability.encodeNat (n + 1)).length
      have h := natBitEncoding_size_mono
        (Nat.le_succ n)
      change (Computability.encodeNat n).length ≤
        (Computability.encodeNat (n + 1)).length at h
      omega

/-- The statement's integer word is at most one bit longer than the
integrated sign-and-constructor code. -/
theorem encodeInt_length_le_intBitEncoding_size_add_one
    (value : ℤ) :
    (encodeInt value).length ≤ intBitEncoding.size value + 1 := by
  cases value with
  | ofNat n =>
      rw [encodeInt_length,
        encodeNat_length_eq_natBitEncoding_size]
      change 1 + (Computability.encodeNat n).length ≤
        (Computability.encodeNat n).length + 1 + 1
      omega
  | negSucc n =>
      rw [encodeInt_length,
        encodeNat_length_eq_natBitEncoding_size]
      change 1 + (Computability.encodeNat (n + 1)).length ≤
        (Computability.encodeNat n).length + 1 + 1
      have h := natBitEncoding_size_succ_le n
      change (Computability.encodeNat (n + 1)).length ≤
        (Computability.encodeNat n).length + 1 at h
      omega

/-- Every integrated rational code has length at most twice the
statement's bracketed rational word. -/
theorem ratBitEncoding_size_le_two_encodeRat_length (value : ℚ) :
    ratBitEncoding.size value ≤ 2 * (encodeRat value).length := by
  have hnum := intBitEncoding_size_le_encodeInt_length value.num
  rw [ratBitEncoding_size, encodeRat_length]
  rw [encodeNat_length_eq_natBitEncoding_size]
  omega

/-- The statement's rational word is at most three bits longer than the
integrated rational code. -/
theorem encodeRat_length_le_ratBitEncoding_size_add_three
    (value : ℚ) :
    (encodeRat value).length ≤ ratBitEncoding.size value + 3 := by
  have hnum :=
    encodeInt_length_le_intBitEncoding_size_add_one value.num
  rw [ratBitEncoding_size, encodeRat_length]
  rw [encodeNat_length_eq_natBitEncoding_size]
  omega

private theorem rationalListBitEncoding_size_cons
    (head : ℚ) (tail : List ℚ) :
    (listBitEncoding ratBitEncoding).size (head :: tail) =
      2 * (ratBitEncoding.size head + 1) +
        (listBitEncoding ratBitEncoding).size tail := by
  simp [listBitEncoding_size, listEncodingTokenCount]
  omega

/-- Framing a rational list with the integrated Boolean encoder costs at
most four times its statement-alphabet word length. -/
theorem rationalListBitEncoding_size_le_four_encodeList_length
    (values : List ℚ) :
    (listBitEncoding ratBitEncoding).size values ≤
      4 * (encodeList encodeRat values).length := by
  induction values with
  | nil =>
      simp [listBitEncoding_size,
        listEncodingTokenCount, encodeList_length]
  | cons head tail ih =>
      rw [rationalListBitEncoding_size_cons,
        encodeList_length_cons]
      have hhead :=
        ratBitEncoding_size_le_two_encodeRat_length head
      omega

/-- The statement's rational-list word also has a linear bound in the
integrated framed-list bit length. -/
theorem encodeList_length_le_four_rationalListBitEncoding_size
    (values : List ℚ) :
    (encodeList encodeRat values).length ≤
      4 * (listBitEncoding ratBitEncoding).size values := by
  induction values with
  | nil =>
      simp [listBitEncoding_size,
        listEncodingTokenCount, encodeList_length]
  | cons head tail ih =>
      rw [rationalListBitEncoding_size_cons,
        encodeList_length_cons]
      have hhead :=
        encodeRat_length_le_ratBitEncoding_size_add_three head
      omega

/-- A decodable Boolean encoding of exact presentation values using the
fixed rational coordinate tuple and the integrated rational encoder. -/
noncomputable def coordinateRatBitEncoding {d : ℕ}
    (P : Presentation d) : BitEncoding P.K where
  encode value :=
    (finitePiBitEncoding
      (fun _ : Fin P.dimension => ratBitEncoding)).encode
      (P.coordinates value)
  decode bits :=
    P.coordinates.symm <$>
      (finitePiBitEncoding
        (fun _ : Fin P.dimension => ratBitEncoding)).decode bits
  decode_encode value := by
    rw [(finitePiBitEncoding
      (fun _ : Fin P.dimension => ratBitEncoding)).decode_encode]
    simp

/-- The bridge's coordinate encoding is exactly the one used by the
standard-machine field arithmetic programs. -/
theorem coordinateRatBitEncoding_eq_bitEncoding
    {d : ℕ} (P : Presentation d) :
    coordinateRatBitEncoding P = P.bitEncoding := by
  rfl

/-- The finite-coordinate encoding has exactly the bit length of the
corresponding framed rational list. -/
theorem coordinateRatBitEncoding_size
    {d : ℕ} (P : Presentation d) (value : P.K) :
    (coordinateRatBitEncoding P).size value =
      (listBitEncoding ratBitEncoding).size
        (List.ofFn (P.coordinates value)) := by
  change
    ((listBitEncoding bitstringEncoding).encode
      (List.ofFn fun index : Fin P.dimension =>
        ratBitEncoding.encode ((P.coordinates value) index))).length = _
  have h :=
    listBitEncoding_encode_map_of_encode_eq
      ratBitEncoding bitstringEncoding
      ratBitEncoding.encode
      (fun _ => rfl)
      (List.ofFn (P.coordinates value))
  simpa only [List.map_ofFn, Function.comp_def,
    bitstringEncoding_encode,
    BitEncoding.size] using congrArg List.length h

/-- The integrated exact-value bits have a linear bound in the
challenge's exact-value word length, including a zero-dimensional field. -/
theorem coordinateRatBitEncoding_size_le_four_encodeValue_length
    {d : ℕ} (P : Presentation d) (value : P.K) :
    (coordinateRatBitEncoding P).size value ≤
      4 * (encodeValue P value).length := by
  rw [coordinateRatBitEncoding_size]
  exact rationalListBitEncoding_size_le_four_encodeList_length _

/-- The challenge's exact-value word has a linear bound in the integrated
coordinate bits. -/
theorem encodeValue_length_le_four_coordinateRatBitEncoding_size
    {d : ℕ} (P : Presentation d) (value : P.K) :
    (encodeValue P value).length ≤
      4 * (coordinateRatBitEncoding P).size value := by
  rw [coordinateRatBitEncoding_size]
  exact encodeList_length_le_four_rationalListBitEncoding_size _

/-- The exact coordinate representation and the challenge's three-bit
alphabet representation have linearly comparable sizes. -/
theorem coordinateRatBitEncoding_size_le_four_valueBitEncoding_size
    {d : ℕ} (P : Presentation d) (value : P.K) :
    (coordinateRatBitEncoding P).size value ≤
      4 * (valueBitEncoding P).size value := by
  have h := coordinateRatBitEncoding_size_le_four_encodeValue_length
    P value
  rw [valueBitEncoding, bitizedEncoding_size]
  omega

theorem valueBitEncoding_size_le_twelve_coordinateRatBitEncoding_size
    {d : ℕ} (P : Presentation d) (value : P.K) :
    (valueBitEncoding P).size value ≤
      12 * (coordinateRatBitEncoding P).size value := by
  have h := encodeValue_length_le_four_coordinateRatBitEncoding_size
    P value
  rw [valueBitEncoding, bitizedEncoding_size]
  omega

theorem polynomiallyRelated_value_coordinateRatBitEncoding
    {d : ℕ} (P : Presentation d) :
    Undec.Core.Holant.Complexity.PolynomiallyRelatedEncodings
      (valueBitEncoding P) (coordinateRatBitEncoding P) := by
  constructor
  · refine ⟨12, 1, ?_⟩
    intro value
    simpa only [pow_one] using
      (valueBitEncoding_size_le_twelve_coordinateRatBitEncoding_size
        P value).trans (by omega)
  · refine ⟨4, 1, ?_⟩
    intro value
    simpa only [pow_one] using
      (coordinateRatBitEncoding_size_le_four_valueBitEncoding_size
        P value).trans (by omega)

/-- The official three-bit value representation and the actual field
arithmetic program representation have linearly comparable lengths. -/
theorem polynomiallyRelated_value_fieldBitEncoding
    {d : ℕ} (P : Presentation d) :
    Undec.Core.Holant.Complexity.PolynomiallyRelatedEncodings
      (valueBitEncoding P) P.bitEncoding := by
  simpa only [coordinateRatBitEncoding_eq_bitEncoding] using
    polynomiallyRelated_value_coordinateRatBitEncoding P

end Undec.Core.Holant.Bridge
