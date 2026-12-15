module

public import Undec.Core.Holant.Bridge.ChallengeFramedEncoding

/-!
# Bracket structure of statement encodings

The statement's outer list serialization can be streamed only when the
brackets inside each element are properly nested. This grammar records that
property independently of any decoder or machine. In particular, every
encoded planar query and every encoded exact value has exactly one outer
bracket pair enclosing a balanced interior.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement

/-- Properly nested bracket words. Bit symbols, commas and blanks carry no
bracket effect. -/
inductive BracketWord : List Alphabet → Prop
  | empty : BracketWord []
  | atom (symbol : Alphabet)
      (hbra : symbol ≠ .bra) (hket : symbol ≠ .ket) :
      BracketWord [symbol]
  | append {first second : List Alphabet}
      (hfirst : BracketWord first)
      (hsecond : BracketWord second) :
      BracketWord (first ++ second)
  | wrap {interior : List Alphabet}
      (hinterior : BracketWord interior) :
      BracketWord (.bra :: interior ++ [.ket])

/-- A single outer bracket pair around a balanced interior. -/
def WrappedBracketWord (word : List Alphabet) : Prop :=
  ∃ interior, BracketWord interior ∧
    word = .bra :: interior ++ [.ket]

theorem WrappedBracketWord.bracketWord {word : List Alphabet}
    (h : WrappedBracketWord word) : BracketWord word := by
  obtain ⟨interior, hinterior, rfl⟩ := h
  exact BracketWord.wrap hinterior

theorem BracketWord.bits (bits : List Bool) :
    BracketWord (bits.map Computability.Γ'.bit) := by
  induction bits with
  | nil => exact .empty
  | cons bit bits ih =>
      exact .append (.atom (.bit bit) (by simp) (by simp)) ih

theorem BracketWord.flatMap
    {α : Type} (encode : α → List Alphabet)
    (values : List α)
    (hencode : ∀ value ∈ values, BracketWord (encode value)) :
    BracketWord (values.flatMap encode) := by
  induction values with
  | nil => exact .empty
  | cons value values ih =>
      exact .append
        (hencode value (by simp))
        (ih (by
          intro tail htail
          exact hencode tail (by simp [htail])))

theorem bracketWord_encodeNat (n : ℕ) :
    BracketWord (encodeNat n) := by
  exact BracketWord.bits (Computability.encodeNat n)

theorem bracketWord_encodeBits (bits : List Bool) :
    BracketWord (encodeBits bits) :=
  BracketWord.bits bits

theorem bracketWord_encodeInt (z : ℤ) :
    BracketWord (encodeInt z) := by
  change BracketWord
    ([Computability.Γ'.bit (decide (z < 0))] ++ encodeNat z.natAbs)
  exact .append
    (.atom (.bit (decide (z < 0))) (by simp) (by simp))
    (bracketWord_encodeNat _)

theorem bracketWord_encodePair
    {α β : Type} (encodeA : α → List Alphabet)
    (encodeB : β → List Alphabet)
    (pair : α × β)
    (hA : BracketWord (encodeA pair.1))
    (hB : BracketWord (encodeB pair.2)) :
    BracketWord (encodePair encodeA encodeB pair) := by
  have hbody : BracketWord
      (encodeA pair.1 ++ [.comma] ++ encodeB pair.2) := by
    simpa only [List.append_assoc] using
      (BracketWord.append hA
        (BracketWord.append
          (BracketWord.atom .comma (by decide) (by decide)) hB))
  simpa [encodePair, List.append_assoc] using BracketWord.wrap hbody

theorem wrapped_encodePair
    {α β : Type} (encodeA : α → List Alphabet)
    (encodeB : β → List Alphabet)
    (pair : α × β)
    (hA : BracketWord (encodeA pair.1))
    (hB : BracketWord (encodeB pair.2)) :
    WrappedBracketWord (encodePair encodeA encodeB pair) := by
  refine ⟨encodeA pair.1 ++ [.comma] ++ encodeB pair.2, ?_, ?_⟩
  · simpa only [List.append_assoc] using
      (BracketWord.append hA
        (BracketWord.append
          (BracketWord.atom .comma (by decide) (by decide)) hB))
  · simp [encodePair, List.append_assoc]

theorem bracketWord_encodeList
    {α : Type} (encode : α → List Alphabet)
    (values : List α)
    (hencode : ∀ value ∈ values, BracketWord (encode value)) :
    BracketWord (encodeList encode values) := by
  have hentry (value : α) (hvalue : value ∈ values) :
      BracketWord (.comma :: encode value) := by
    change BracketWord ([.comma] ++ encode value)
    exact .append (.atom .comma (by decide) (by decide))
      (hencode value hvalue)
  have hbody := BracketWord.flatMap
    (fun value => .comma :: encode value) values hentry
  simpa only [encodeList, List.singleton_append] using
    BracketWord.wrap hbody

theorem wrapped_encodeList
    {α : Type} (encode : α → List Alphabet)
    (values : List α)
    (hencode : ∀ value ∈ values, BracketWord (encode value)) :
    WrappedBracketWord (encodeList encode values) := by
  refine ⟨values.flatMap (fun value => .comma :: encode value), ?_, ?_⟩
  · apply BracketWord.flatMap
    intro value hvalue
    change BracketWord ([.comma] ++ encode value)
    exact .append (.atom .comma (by decide) (by decide))
      (hencode value hvalue)
  · simp [encodeList]

theorem bracketWord_encodeRat (q : ℚ) :
    BracketWord (encodeRat q) := by
  exact bracketWord_encodePair encodeInt encodeNat _
    (bracketWord_encodeInt _) (bracketWord_encodeNat _)

theorem bracketWord_encodeValue {d : ℕ}
    (P : Presentation d) (value : P.K) :
    BracketWord (encodeValue P value) := by
  apply bracketWord_encodeList
  intro q _
  exact bracketWord_encodeRat q

theorem wrapped_encodeValue {d : ℕ}
    (P : Presentation d) (value : P.K) :
    WrappedBracketWord (encodeValue P value) := by
  apply wrapped_encodeList
  intro q _
  exact bracketWord_encodeRat q

theorem bracketWord_encodeRow {edges : ℕ}
    (row : Row edges) :
    BracketWord (encodeRow row) := by
  apply bracketWord_encodePair
  · exact bracketWord_encodeNat _
  · apply bracketWord_encodeList
    intro edge _
    exact bracketWord_encodeNat edge.val

theorem bracketWord_encodeRawCode (code : RawCode) :
    BracketWord (encodeRawCode code) := by
  have hleft : BracketWord (encodeList encodeRow code.left) := by
    apply bracketWord_encodeList
    intro row _
    exact bracketWord_encodeRow row
  have hright : BracketWord (encodeList encodeRow code.right) := by
    apply bracketWord_encodeList
    intro row _
    exact bracketWord_encodeRow row
  have hbody : BracketWord
      (encodeNat code.edgeCount ++ [.comma] ++
        encodeList encodeRow code.left ++ [.comma] ++
        encodeList encodeRow code.right) := by
    simpa only [List.append_assoc] using
      (BracketWord.append (bracketWord_encodeNat _)
        (BracketWord.append
          (BracketWord.atom .comma (by decide) (by decide))
          (BracketWord.append hleft
            (BracketWord.append
              (BracketWord.atom .comma (by decide) (by decide)) hright))))
  simpa [encodeRawCode, List.append_assoc] using BracketWord.wrap hbody

theorem wrapped_encodeRawCode (code : RawCode) :
    WrappedBracketWord (encodeRawCode code) := by
  have hleft : BracketWord (encodeList encodeRow code.left) := by
    apply bracketWord_encodeList
    intro row _
    exact bracketWord_encodeRow row
  have hright : BracketWord (encodeList encodeRow code.right) := by
    apply bracketWord_encodeList
    intro row _
    exact bracketWord_encodeRow row
  refine ⟨encodeNat code.edgeCount ++ [.comma] ++
    encodeList encodeRow code.left ++ [.comma] ++
    encodeList encodeRow code.right, ?_, ?_⟩
  · simpa only [List.append_assoc] using
      (BracketWord.append (bracketWord_encodeNat _)
        (BracketWord.append
          (BracketWord.atom .comma (by decide) (by decide))
          (BracketWord.append hleft
            (BracketWord.append
              (BracketWord.atom .comma (by decide) (by decide)) hright))))
  · simp [encodeRawCode, List.append_assoc]

theorem wrapped_encodePlaneInput {d : ℕ}
    (P : Presentation d) (input : PlaneInput P) :
    WrappedBracketWord (encodePlaneInput P input) :=
  wrapped_encodeRawCode input.val

/-- Encoded words with a certified outer bracket pair. The proof is erased
from both serializations. -/
abbrev WrappedWord :=
  { word : List Alphabet // WrappedBracketWord word }

noncomputable def wrappedWordBitEncoding : BitEncoding WrappedWord :=
  bitizedEncoding Subtype.val Subtype.val_injective

def planeInputWrappedWord {d : ℕ}
    (P : Presentation d) (input : PlaneInput P) : WrappedWord :=
  ⟨encodePlaneInput P input, wrapped_encodePlaneInput P input⟩

def valueWrappedWord {d : ℕ}
    (P : Presentation d) (value : P.K) : WrappedWord :=
  ⟨encodeValue P value, wrapped_encodeValue P value⟩

@[simp] theorem planeInputWrappedWord_val {d : ℕ}
    (P : Presentation d) (input : PlaneInput P) :
    (planeInputWrappedWord P input).val =
      encodePlaneInput P input := rfl

@[simp] theorem valueWrappedWord_val {d : ℕ}
    (P : Presentation d) (value : P.K) :
    (valueWrappedWord P value).val =
      encodeValue P value := rfl

/-- Entry prefixes in the statement's bracketed list. -/
def wrappedListBody : List WrappedWord → List Alphabet
  | [] => []
  | word :: words => .comma :: word.val ++ wrappedListBody words

@[simp] theorem wrappedListBody_eq_flatMap
    (words : List WrappedWord) :
    wrappedListBody words =
      words.flatMap (fun word => .comma :: word.val) := by
  induction words with
  | nil => rfl
  | cons word words ih =>
      simp [wrappedListBody, ih]

theorem encodeList_wrappedWords (words : List WrappedWord) :
    encodeList Subtype.val words =
      .bra :: wrappedListBody words ++ [.ket] := by
  simp [encodeList, wrappedListBody_eq_flatMap]

theorem encodeList_planeInput_map {d : ℕ}
    (P : Presentation d) (inputs : List (PlaneInput P)) :
    encodeList Subtype.val (inputs.map (planeInputWrappedWord P)) =
      encodeList (encodePlaneInput P) inputs := by
  simp [encodeList, List.flatMap_map]

theorem encodeList_value_map {d : ℕ}
    (P : Presentation d) (values : List P.K) :
    encodeList Subtype.val (values.map (valueWrappedWord P)) =
      encodeList (encodeValue P) values := by
  simp [encodeList, List.flatMap_map]

theorem framed_planeInput_map {d : ℕ}
    (P : Presentation d) (inputs : List (PlaneInput P)) :
    (listBitEncoding wrappedWordBitEncoding).encode
        (inputs.map (planeInputWrappedWord P)) =
      (listBitEncoding (planeInputBitEncoding P)).encode inputs := by
  apply listBitEncoding_encode_map_of_encode_eq
  intro input
  rfl

theorem framed_value_map {d : ℕ}
    (P : Presentation d) (values : List P.K) :
    (listBitEncoding wrappedWordBitEncoding).encode
        (values.map (valueWrappedWord P)) =
      (listBitEncoding (valueBitEncoding P)).encode values := by
  apply listBitEncoding_encode_map_of_encode_eq
  intro value
  rfl

end Undec.Core.Holant.Bridge
