module

public import Undec.Core.Holant.Statement.EncodingSize
public import Undec.Core.Holant.Encoding.List

/-!
# Boolean framing for the statement's finite alphabet

The statement uses Mathlib's six-symbol `Γ'` alphabet. The structured list
machine uses Boolean words with two-bit element frames. This file gives a
fixed-width Boolean representation of statement symbols and compares the
length of an entire framed list with the statement's bracketed list code.
The comparison does not assert a machine translation between the alphabets.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement

/-- A fixed three-bit code for each of the six statement symbols. -/
def encodeAlphabetSymbol : Alphabet → List Bool
  | .bra => [false, false, false]
  | .ket => [false, false, true]
  | .comma => [false, true, false]
  | .bit false => [false, true, true]
  | .bit true => [true, false, false]
  | .blank => [true, false, true]

/-- Encode a statement word by concatenating its three-bit symbols. -/
def encodeAlphabetWord (word : List Alphabet) : List Bool :=
  word.flatMap encodeAlphabetSymbol

/-- Parse a single three-bit statement symbol. -/
protected def decodeAlphabetSymbol : Bool → Bool → Bool → Option Alphabet
  | false, false, false => some .bra
  | false, false, true => some .ket
  | false, true, false => some .comma
  | false, true, true => some (.bit false)
  | true, false, false => some (.bit true)
  | true, false, true => some .blank
  | _, _, _ => none

open Undec.Core.Holant.Bridge (decodeAlphabetSymbol)

/-- Parse exactly three Boolean bits per statement symbol. -/
def decodeAlphabetWord : List Bool → Option (List Alphabet)
  | [] => some []
  | first :: second :: third :: rest => do
      let symbol ← decodeAlphabetSymbol first second third
      let suffix ← decodeAlphabetWord rest
      pure (symbol :: suffix)
  | _ => none

@[simp] theorem decodeAlphabetWord_encodeAlphabetWord
    (word : List Alphabet) :
    decodeAlphabetWord (encodeAlphabetWord word) = some word := by
  induction word with
  | nil => rfl
  | cons symbol word ih =>
      change decodeAlphabetWord
          (encodeAlphabetSymbol symbol ++ encodeAlphabetWord word) =
        some (symbol :: word)
      cases symbol with
      | bra => simp [encodeAlphabetSymbol,
          decodeAlphabetWord, decodeAlphabetSymbol, ih]
      | ket => simp [encodeAlphabetSymbol,
          decodeAlphabetWord, decodeAlphabetSymbol, ih]
      | comma => simp [encodeAlphabetSymbol,
          decodeAlphabetWord, decodeAlphabetSymbol, ih]
      | bit bit =>
          cases bit <;>
            simp [encodeAlphabetSymbol,
              decodeAlphabetWord, decodeAlphabetSymbol, ih]
      | blank => simp [encodeAlphabetSymbol,
          decodeAlphabetWord, decodeAlphabetSymbol, ih]

theorem encodeAlphabetWord_injective :
    Function.Injective encodeAlphabetWord := by
  intro first second h
  have := congrArg decodeAlphabetWord h
  simpa using this

/-- Decodable fixed-width representation of an arbitrary statement word. -/
def alphabetWordBitEncoding : BitEncoding (List Alphabet) where
  encode := encodeAlphabetWord
  decode := decodeAlphabetWord
  decode_encode := decodeAlphabetWord_encodeAlphabetWord

@[simp] theorem encodeAlphabetSymbol_length
    (symbol : Alphabet) :
    (encodeAlphabetSymbol symbol).length = 3 := by
  cases symbol with
  | bra => rfl
  | ket => rfl
  | comma => rfl
  | bit bit => cases bit <;> rfl
  | blank => rfl

@[simp] theorem encodeAlphabetWord_length
    (word : List Alphabet) :
    (encodeAlphabetWord word).length = 3 * word.length := by
  induction word with
  | nil => rfl
  | cons symbol word ih =>
      simp [encodeAlphabetWord]
      omega

@[simp] theorem alphabetWordBitEncoding_size
    (word : List Alphabet) :
    alphabetWordBitEncoding.size word = 3 * word.length := by
  simp [BitEncoding.size, alphabetWordBitEncoding]

/-- A bit encoding induced by an injective statement-alphabet encoding.
The decoder is chosen from the range; only the encoder is used in machine
claims below. -/
noncomputable def bitizedEncoding {α : Type}
    (encode : α → List Alphabet)
    (hinj : Function.Injective encode) : BitEncoding α := by
  classical
  refine {
    encode := fun value => encodeAlphabetWord (encode value)
    decode := fun bits =>
      if h : ∃ value, encodeAlphabetWord (encode value) = bits then
        some (Classical.choose h)
      else none
    decode_encode := ?_
  }
  intro value
  have h : ∃ result, encodeAlphabetWord (encode result) =
      encodeAlphabetWord (encode value) := ⟨value, rfl⟩
  rw [dite_eq_left h]
  congr 1
  apply hinj
  apply encodeAlphabetWord_injective
  exact Classical.choose_spec h

@[simp] theorem bitizedEncoding_encode {α : Type}
    (encode : α → List Alphabet)
    (hinj : Function.Injective encode) (value : α) :
    (bitizedEncoding encode hinj).encode value =
      encodeAlphabetWord (encode value) :=
  rfl

@[simp] theorem bitizedEncoding_size {α : Type}
    (encode : α → List Alphabet)
    (hinj : Function.Injective encode) (value : α) :
    (bitizedEncoding encode hinj).size value =
      3 * (encode value).length := by
  simp [BitEncoding.size]

/-- One added list element contributes six bits per statement symbol and
two framing bits. -/
theorem bitizedList_size_cons {α : Type}
    (encode : α → List Alphabet)
    (hinj : Function.Injective encode)
    (value : α) (values : List α) :
    (listBitEncoding (bitizedEncoding encode hinj)).size
        (value :: values) =
      6 * (encode value).length + 2 +
        (listBitEncoding (bitizedEncoding encode hinj)).size values := by
  simp only [listBitEncoding_size, listEncodingTokenCount,
    bitizedEncoding_size]
  omega

/-- Statement bracketed-list length and Boolean framed-list length are
linearly equivalent for any injectively encoded entry type. -/
theorem encodeList_length_le_bitizedList_size {α : Type}
    (encode : α → List Alphabet)
    (hinj : Function.Injective encode)
    (values : List α) :
    (encodeList encode values).length ≤
      (listBitEncoding (bitizedEncoding encode hinj)).size values := by
  induction values with
  | nil => simp [encodeList, listBitEncoding_size,
      listEncodingTokenCount]
  | cons value values ih =>
      rw [encodeList_length_cons, bitizedList_size_cons]
      omega

theorem bitizedList_size_le_six_encodeList_length {α : Type}
    (encode : α → List Alphabet)
    (hinj : Function.Injective encode)
    (values : List α) :
    (listBitEncoding (bitizedEncoding encode hinj)).size values ≤
      6 * (encodeList encode values).length := by
  induction values with
  | nil => simp [encodeList, listBitEncoding_size,
      listEncodingTokenCount]
  | cons value values ih =>
      rw [encodeList_length_cons, bitizedList_size_cons]
      omega

/-- Boolean form of the statement's planar-input encoding. -/
noncomputable def planeInputBitEncoding {d : ℕ}
    (P : Presentation d) : BitEncoding (PlaneInput P) :=
  bitizedEncoding (encodePlaneInput P)
    (encodePlaneInput_injective P)

/-- Boolean form of the statement's exact-value encoding. -/
noncomputable def valueBitEncoding {d : ℕ}
    (P : Presentation d) : BitEncoding P.K :=
  bitizedEncoding (encodeValue P)
    (encodeValue_injective P)

/-- Three-bit Boolean form of the statement's original bitstring code. -/
noncomputable def statementBitsBitEncoding : BitEncoding (List Bool) :=
  bitizedEncoding encodeBits encodeBits_injective

/-- Three-bit Boolean form of a complete statement answer transcript. -/
noncomputable def answerListBitEncoding {d : ℕ}
    (P : Presentation d) : BitEncoding (List P.K) :=
  bitizedEncoding (encodeList (encodeValue P))
    (encodeValueList_injective P)

/-- Three-bit Boolean form of the input supplied to a reduction's recovery
machine. -/
noncomputable def recoveryInputBitEncoding {d : ℕ}
    (P : Presentation d) : BitEncoding (List Bool × List P.K) :=
  bitizedEncoding (encodeRecoveryInput P)
    (encodeRecoveryInput_injective P)

theorem queryList_length_le_framedSize {d : ℕ}
    (P : Presentation d) (queries : List (PlaneInput P)) :
    (encodeList (encodePlaneInput P) queries).length ≤
      (listBitEncoding (planeInputBitEncoding P)).size queries :=
  encodeList_length_le_bitizedList_size _ _ _

theorem framedQuerySize_le_six_queryList_length {d : ℕ}
    (P : Presentation d) (queries : List (PlaneInput P)) :
    (listBitEncoding (planeInputBitEncoding P)).size queries ≤
      6 * (encodeList (encodePlaneInput P) queries).length :=
  bitizedList_size_le_six_encodeList_length _ _ _

theorem answerList_length_le_framedSize {d : ℕ}
    (P : Presentation d) (answers : List P.K) :
    (encodeList (encodeValue P) answers).length ≤
      (listBitEncoding (valueBitEncoding P)).size answers :=
  encodeList_length_le_bitizedList_size _ _ _

theorem framedAnswerSize_le_six_answerList_length {d : ℕ}
    (P : Presentation d) (answers : List P.K) :
    (listBitEncoding (valueBitEncoding P)).size answers ≤
      6 * (encodeList (encodeValue P) answers).length :=
  bitizedList_size_le_six_encodeList_length _ _ _

end Undec.Core.Holant.Bridge
