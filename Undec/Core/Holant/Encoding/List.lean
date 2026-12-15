module

public import Undec.Core.Holant.Encoding.Basic

/-!
# Self-delimiting list encodings

An explicit Boolean encoding of lists built from any element
`BitEncoding`. Four fixed-width two-bit tokens represent a payload zero,
payload one, an element separator, and end-of-list. The format is
self-delimiting and its exact length is exposed for later polynomial size
proofs.
-/

@[expose] public section

namespace Undec.Core.Holant

private inductive FrameToken
  | bit (value : Bool)
  | separator
  | finish
  deriving DecidableEq

private def FrameToken.encode : FrameToken → List Bool
  | .bit false => [false, false]
  | .bit true => [false, true]
  | .separator => [true, false]
  | .finish => [true, true]

private def FrameToken.decode (first second : Bool) : FrameToken :=
  match first, second with
  | false, value => .bit value
  | true, false => .separator
  | true, true => .finish

private def encodeTokens : List FrameToken → List Bool
  | [] => []
  | token :: tokens => token.encode ++ encodeTokens tokens

/-- Expand an opaque element payload into the payload-token part of the
self-delimiting list format.  Every payload bit is preceded by `false`, so
neither separator token begins inside an element payload. -/
def framedListPayload : List Bool → List Bool
  | [] => []
  | bit :: bits =>
      false :: bit :: framedListPayload bits

@[simp]
theorem framedListPayload_nil :
    framedListPayload [] = [] :=
  rfl

@[simp]
theorem framedListPayload_cons
    (bit : Bool) (bits : List Bool) :
    framedListPayload (bit :: bits) =
      false :: bit :: framedListPayload bits :=
  rfl

@[simp]
theorem framedListPayload_append
    (first second : List Bool) :
    framedListPayload (first ++ second) =
      framedListPayload first ++
        framedListPayload second := by
  induction first with
  | nil =>
      rfl
  | cons bit first induction =>
      simp [framedListPayload, induction]

@[simp]
theorem framedListPayload_length
    (bits : List Bool) :
    (framedListPayload bits).length =
      2 * bits.length := by
  induction bits with
  | nil =>
      rfl
  | cons bit bits induction =>
      simp [framedListPayload, induction]
      omega

private def decodeTokens : List Bool → Option (List FrameToken)
  | [] => some []
  | first :: second :: bits =>
      (FrameToken.decode first second :: ·) <$> decodeTokens bits
  | [_] => none

private theorem decodeTokens_encodeTokens (tokens : List FrameToken) :
    decodeTokens (encodeTokens tokens) = some tokens := by
  induction tokens with
  | nil => rfl
  | cons token tokens ih =>
      cases token with
      | bit value =>
          cases value <;>
            simp [encodeTokens, FrameToken.encode, FrameToken.decode,
              decodeTokens, ih]
      | separator =>
          simp [encodeTokens, FrameToken.encode, FrameToken.decode,
            decodeTokens, ih]
      | finish =>
          simp [encodeTokens, FrameToken.encode, FrameToken.decode,
            decodeTokens, ih]

private def encodeListTokens {α : Type*} (encoding : BitEncoding α) :
    List α → List FrameToken
  | [] => [.finish]
  | value :: values =>
      (encoding.encode value).map .bit ++
        .separator :: encodeListTokens encoding values

/-- The encoded frame for one list element: its opaque payload tokens
followed by the separator token `10`. -/
def framedListElement {α : Type*}
    (encoding : BitEncoding α) (value : α) :
    List Bool :=
  framedListPayload (encoding.encode value) ++
    [true, false]

/-- Concatenation of all element frames, excluding the final list token
`11`.  Separating the body from that fixed terminator is useful for
representation-level machines without changing the public encoding. -/
def framedListBody {α : Type*}
    (encoding : BitEncoding α) :
    List α → List Bool
  | [] => []
  | value :: values =>
      framedListElement encoding value ++
        framedListBody encoding values

@[simp]
theorem framedListBody_nil {α : Type*}
    (encoding : BitEncoding α) :
    framedListBody encoding [] = [] :=
  rfl

@[simp]
theorem framedListBody_cons {α : Type*}
    (encoding : BitEncoding α)
    (value : α) (values : List α) :
    framedListBody encoding (value :: values) =
      framedListElement encoding value ++
        framedListBody encoding values :=
  rfl

@[simp]
theorem framedListBody_append {α : Type*}
    (encoding : BitEncoding α)
    (first second : List α) :
    framedListBody encoding (first ++ second) =
      framedListBody encoding first ++
        framedListBody encoding second := by
  induction first with
  | nil =>
      rfl
  | cons value values induction =>
      simp [framedListBody, induction,
        List.append_assoc]

/-- The framed body of a flattened list is the concatenation of the framed
bodies of its blocks. -/
@[simp]
theorem framedListBody_flatten {α : Type*}
    (encoding : BitEncoding α)
    (blocks : List (List α)) :
    framedListBody encoding blocks.flatten =
      (blocks.map
        (framedListBody encoding)).flatten := by
  induction blocks with
  | nil =>
      rfl
  | cons block blocks induction =>
      simp [framedListBody_append,
        induction]

@[simp]
theorem framedListBody_singleton {α : Type*}
    (encoding : BitEncoding α)
    (value : α) :
    framedListBody encoding [value] =
      framedListElement encoding value := by
  simp [framedListBody]

@[simp]
theorem framedListElement_length {α : Type*}
    (encoding : BitEncoding α) (value : α) :
    (framedListElement encoding value).length =
      2 * (encoding.size value + 1) := by
  simp [framedListElement, BitEncoding.size,
    Nat.mul_add]

private theorem encodeTokens_payload_append
    (bits : List Bool) (tokens : List FrameToken) :
    encodeTokens
        (bits.map FrameToken.bit ++ tokens) =
      framedListPayload bits ++
        encodeTokens tokens := by
  induction bits with
  | nil =>
      rfl
  | cons bit bits induction =>
      cases bit <;>
        simp [encodeTokens, FrameToken.encode,
          framedListPayload, induction]

private def parseListTokens {α : Type*} (encoding : BitEncoding α) :
    List FrameToken → List Bool → Option (List α)
  | [], _ => none
  | .bit value :: tokens, reversedBits =>
      parseListTokens encoding tokens (value :: reversedBits)
  | .separator :: tokens, reversedBits => do
      let value ← encoding.decode reversedBits.reverse
      let values ← parseListTokens encoding tokens []
      pure (value :: values)
  | .finish :: tokens, reversedBits =>
      if tokens = [] ∧ reversedBits = [] then some [] else none

private theorem parseListTokens_bit_prefix {α : Type*}
    (encoding : BitEncoding α) (bits : List Bool)
    (tokens : List FrameToken) (reversedBits : List Bool) :
    parseListTokens encoding
        (bits.map FrameToken.bit ++ tokens) reversedBits =
      parseListTokens encoding tokens (bits.reverse ++ reversedBits) := by
  induction bits generalizing reversedBits with
  | nil => rfl
  | cons bit bits ih =>
      simp only [List.map_cons, List.cons_append, parseListTokens]
      rw [ih]
      simp [List.reverse_cons, List.append_assoc]

private theorem parseListTokens_encodeListTokens {α : Type*}
    (encoding : BitEncoding α) (values : List α) :
    parseListTokens encoding (encodeListTokens encoding values) [] =
      some values := by
  induction values with
  | nil => rfl
  | cons value values ih =>
      rw [encodeListTokens]
      rw [parseListTokens_bit_prefix]
      simp [parseListTokens, encoding.decode_encode, ih]

/-- Encode a list by two-bit payload tokens, an element separator after
every encoded element, and one final end token. -/
@[no_expose]
def listBitEncoding {α : Type*}
    (encoding : BitEncoding α) : BitEncoding (List α) where
  encode values := encodeTokens (encodeListTokens encoding values)
  decode bits :=
    match decodeTokens bits with
    | none => none
    | some tokens => parseListTokens encoding tokens []
  decode_encode values := by
    rw [decodeTokens_encodeTokens]
    exact parseListTokens_encodeListTokens encoding values

/-- The public list encoding is its concatenated element-frame body followed
by the fixed finish token `11`.  This theorem is the complete representation
interface needed by machines which preserve opaque element payloads. -/
theorem listBitEncoding_encode_eq_body {α : Type*}
    (encoding : BitEncoding α) (values : List α) :
    (listBitEncoding encoding).encode values =
      framedListBody encoding values ++
        [true, true] := by
  induction values with
  | nil =>
      rfl
  | cons value values induction =>
      change
        encodeTokens
            ((encoding.encode value).map
                FrameToken.bit ++
              .separator ::
                encodeListTokens encoding values) =
          framedListElement encoding value ++
            framedListBody encoding values ++
              [true, true]
      rw [encodeTokens_payload_append]
      simp only [encodeTokens, FrameToken.encode]
      change
        encodeTokens (encodeListTokens encoding values) =
          framedListBody encoding values ++
            [true, true] at induction
      rw [induction]
      simp [framedListElement,
        List.append_assoc]

theorem listBitEncoding_encode_nil {α : Type*}
    (encoding : BitEncoding α) :
    (listBitEncoding encoding).encode [] =
      [true, true] := by
  rw [listBitEncoding_encode_eq_body]
  rfl

theorem listBitEncoding_encode_cons {α : Type*}
    (encoding : BitEncoding α)
    (value : α) (values : List α) :
    (listBitEncoding encoding).encode
        (value :: values) =
      framedListElement encoding value ++
        (listBitEncoding encoding).encode
          values := by
  rw [listBitEncoding_encode_eq_body,
    listBitEncoding_encode_eq_body]
  simp [List.append_assoc]

/-- Encoding a concatenated list keeps the first list's element-frame body
and replaces its final `11` token by the complete encoding of the second
list. -/
theorem listBitEncoding_encode_append {α : Type*}
    (encoding : BitEncoding α)
    (first second : List α) :
    (listBitEncoding encoding).encode
        (first ++ second) =
      framedListBody encoding first ++
        (listBitEncoding encoding).encode second := by
  rw [listBitEncoding_encode_eq_body,
    framedListBody_append,
    listBitEncoding_encode_eq_body]
  simp [List.append_assoc]

/-- Exact length relation for concatenated self-delimiting lists.  The two
input encodings contain two final tokens, while the output contains one. -/
theorem listBitEncoding_size_append {α : Type*}
    (encoding : BitEncoding α)
    (first second : List α) :
    (listBitEncoding encoding).size
          (first ++ second) + 2 =
      (listBitEncoding encoding).size first +
        (listBitEncoding encoding).size second := by
  simp only [BitEncoding.size,
    listBitEncoding_encode_eq_body,
    framedListBody_append,
    List.length_append, List.length_cons,
    List.length_nil]
  omega

/-- Mapping every semantic element through a representation-preserving
function leaves the complete framed-list word unchanged.  This is the
generic bridge used to specialise raw-word list machines to canonical
semantic encodings. -/
theorem listBitEncoding_encode_map_of_encode_eq
    {α β : Type*}
    (source : BitEncoding α)
    (target : BitEncoding β)
    (function : α → β)
    (encode_eq :
      ∀ value,
        target.encode (function value) =
          source.encode value)
    (values : List α) :
    (listBitEncoding target).encode
        (values.map function) =
      (listBitEncoding source).encode values := by
  induction values with
  | nil =>
      simp [listBitEncoding_encode_nil]
  | cons value values induction =>
      rw [List.map_cons,
        listBitEncoding_encode_cons,
        listBitEncoding_encode_cons]
      simp [framedListElement,
        encode_eq value, induction]

/-- Number of two-bit tokens used by the canonical list encoding. -/
def listEncodingTokenCount {α : Type*}
    (encoding : BitEncoding α) : List α → ℕ
  | [] => 1
  | value :: values =>
      encoding.size value + 1 +
        listEncodingTokenCount encoding values

private theorem encodeTokens_length (tokens : List FrameToken) :
    (encodeTokens tokens).length = 2 * tokens.length := by
  induction tokens with
  | nil => rfl
  | cons token tokens ih =>
      cases token with
      | bit value =>
          cases value <;>
            simp [encodeTokens, FrameToken.encode, ih, Nat.mul_add,
              Nat.add_comm] <;> omega
      | separator =>
          simp [encodeTokens, FrameToken.encode, ih, Nat.mul_add,
            Nat.add_comm]
          omega
      | finish =>
          simp [encodeTokens, FrameToken.encode, ih, Nat.mul_add,
            Nat.add_comm]
          omega

private theorem encodeListTokens_length {α : Type*}
    (encoding : BitEncoding α) (values : List α) :
    (encodeListTokens encoding values).length =
      listEncodingTokenCount encoding values := by
  induction values with
  | nil => rfl
  | cons value values ih =>
      simp [encodeListTokens, listEncodingTokenCount, ih,
        BitEncoding.size, Nat.add_assoc, Nat.add_comm]
      omega

/-- Exact bit length of the self-delimiting list encoding. -/
@[simp]
theorem listBitEncoding_size {α : Type*}
    (encoding : BitEncoding α) (values : List α) :
    (listBitEncoding encoding).size values =
      2 * listEncodingTokenCount encoding values := by
  rw [BitEncoding.size, listBitEncoding, encodeTokens_length,
    encodeListTokens_length]

/-- Reversing the semantic list preserves its exact framed bit length,
independently of the element encoding. -/
@[simp]
theorem listBitEncoding_size_reverse {α : Type*}
    (encoding : BitEncoding α)
    (values : List α) :
    (listBitEncoding encoding).size values.reverse =
      (listBitEncoding encoding).size values := by
  simp only [BitEncoding.size,
    listBitEncoding_encode_eq_body,
    List.length_append, List.length_cons,
    List.length_nil]
  induction values with
  | nil =>
      rfl
  | cons value values induction =>
      simp only [List.reverse_cons,
        framedListBody_append,
        framedListBody_cons,
        framedListBody_nil,
        List.append_nil,
        List.length_append] at induction ⊢
      omega

/-- Erasing one semantic position cannot increase the physical length of
the concatenated framed-list body. -/
theorem framedListBody_length_eraseIdx_le
    {α : Type*}
    (encoding : BitEncoding α)
    (values : List α)
    (index : ℕ) :
    (framedListBody encoding
        (values.eraseIdx index)).length ≤
      (framedListBody encoding values).length := by
  induction values generalizing index with
  | nil =>
      simp
  | cons value values induction =>
      cases index with
      | zero =>
          change
            (framedListBody encoding values).length ≤
              (framedListBody encoding (value :: values)).length
          simp only [framedListBody_cons, List.length_append]
          exact Nat.le_add_left _ _
      | succ index =>
          change
            (framedListBody encoding
                (value :: values.eraseIdx index)).length ≤
              (framedListBody encoding
                (value :: values)).length
          simp only [framedListBody_cons, List.length_append]
          exact
            Nat.add_le_add_left (induction index)
              (framedListElement encoding value).length

/-- Erasing one semantic position cannot increase the complete
self-delimiting list encoding. -/
theorem listBitEncoding_size_eraseIdx_le
    {α : Type*}
    (encoding : BitEncoding α)
    (values : List α)
    (index : ℕ) :
    (listBitEncoding encoding).size
        (values.eraseIdx index) ≤
      (listBitEncoding encoding).size values := by
  simp only [BitEncoding.size,
    listBitEncoding_encode_eq_body,
    List.length_append, List.length_cons,
    List.length_nil]
  exact Nat.add_le_add_right
    (framedListBody_length_eraseIdx_le
      encoding values index) 2

/-- Dropping a prefix cannot increase the complete self-delimiting list
encoding. -/
theorem listBitEncoding_size_drop_le
    {α : Type*}
    (encoding : BitEncoding α)
    (values : List α)
    (count : ℕ) :
    (listBitEncoding encoding).size
        (values.drop count) ≤
      (listBitEncoding encoding).size values := by
  induction count generalizing values with
  | zero =>
      simp
  | succ count induction =>
      cases values with
      | nil =>
          simp
      | cons value values =>
          rw [List.drop_succ_cons]
          exact
            (induction values).trans
              (by
                simpa using
                  listBitEncoding_size_eraseIdx_le
                    encoding (value :: values) 0)

/-- Taking a prefix cannot increase the complete framed-list encoding. -/
theorem listBitEncoding_size_take_le
    {α : Type*} (encoding : BitEncoding α)
    (values : List α) (count : ℕ) :
    (listBitEncoding encoding).size
        (values.take count) ≤
      (listBitEncoding encoding).size values := by
  have happend :=
    listBitEncoding_size_append encoding
      (values.take count) (values.drop count)
  rw [List.take_append_drop] at happend
  have hdrop :
      2 ≤ (listBitEncoding encoding).size
        (values.drop count) := by
    cases values.drop count <;>
      simp [listBitEncoding_size,
        listEncodingTokenCount]; omega
  omega

/-- A uniform element-size bound gives a linear bound on the framed token
count of a list. -/
theorem listEncodingTokenCount_le
    {α : Type*} (encoding : BitEncoding α)
    (values : List α) (elementBound : ℕ)
    (hbound :
      ∀ value ∈ values,
        encoding.size value ≤ elementBound) :
    listEncodingTokenCount encoding values ≤
      values.length * (elementBound + 1) + 1 := by
  induction values with
  | nil =>
      simp [listEncodingTokenCount]
  | cons value values induction =>
      have hvalue : encoding.size value ≤ elementBound :=
        hbound value List.mem_cons_self
      have htail :
          ∀ tailValue ∈ values,
            encoding.size tailValue ≤ elementBound := by
        intro tailValue hmem
        exact hbound tailValue (List.mem_cons_of_mem value hmem)
      have hinduction := induction htail
      simp only [listEncodingTokenCount, List.length_cons]
      calc
        encoding.size value + 1 +
            listEncodingTokenCount encoding values ≤
          (elementBound + 1) +
            (values.length * (elementBound + 1) + 1) :=
          Nat.add_le_add
            (Nat.add_le_add_right hvalue 1)
            hinduction
        _ =
            (values.length + 1) * (elementBound + 1) + 1 := by
          simp [Nat.add_mul, Nat.add_assoc, Nat.add_comm,
            Nat.add_left_comm]

/-- Every list element's encoded payload, including its separator token,
fits inside the token count of the complete self-delimiting list. -/
theorem elementSize_add_one_le_listEncodingTokenCount
    {α : Type*} (encoding : BitEncoding α)
    {value : α} {values : List α}
    (hvalue : value ∈ values) :
    encoding.size value + 1 ≤
      listEncodingTokenCount encoding values := by
  induction values with
  | nil =>
      simp at hvalue
  | cons head tail induction =>
      rw [listEncodingTokenCount]
      rcases List.mem_cons.mp hvalue with rfl | htail
      · exact Nat.le_add_right _ _
      · exact
          (induction htail).trans
            (Nat.le_add_left _ _)

/-- A list's number of elements is at most its framing-token count. -/
theorem length_le_listEncodingTokenCount
    {α : Type*} (encoding : BitEncoding α)
    (values : List α) :
    values.length ≤ listEncodingTokenCount encoding values := by
  induction values with
  | nil =>
      simp [listEncodingTokenCount]
  | cons value values induction =>
      simp only [List.length_cons, listEncodingTokenCount]
      omega

/-- Every element payload is no longer than the complete list bitstring in
which it occurs. -/
theorem elementSize_le_listBitEncodingSize
    {α : Type*} (encoding : BitEncoding α)
    {value : α} {values : List α}
    (hvalue : value ∈ values) :
    encoding.size value ≤
      (listBitEncoding encoding).size values := by
  rw [listBitEncoding_size]
  have htoken :=
    elementSize_add_one_le_listEncodingTokenCount
      encoding hvalue
  omega

/-- The number of represented elements is bounded by the complete
self-delimiting list bit length. -/
theorem length_le_listBitEncodingSize
    {α : Type*} (encoding : BitEncoding α)
    (values : List α) :
    values.length ≤
      (listBitEncoding encoding).size values := by
  rw [listBitEncoding_size]
  have htoken :=
    length_le_listEncodingTokenCount encoding values
  omega

/-- For a nested list, the total number of represented inner elements is
bounded by the complete nested-list bit length. -/
theorem sum_lengths_le_nestedListBitEncodingSize
    {α : Type*} (encoding : BitEncoding α)
    (rows : List (List α)) :
    (rows.map List.length).sum ≤
      (listBitEncoding (listBitEncoding encoding)).size rows := by
  induction rows with
  | nil =>
      simp [listBitEncoding_size, listEncodingTokenCount]
  | cons row rows induction =>
      rw [listBitEncoding_size]
      simp only [listEncodingTokenCount, List.map_cons,
        List.sum_cons]
      rw [listBitEncoding_size] at induction
      have hrow :=
        length_le_listBitEncodingSize encoding row
      omega

/-- The corresponding bit-length bound for the self-delimiting list
encoding. -/
theorem listBitEncoding_size_le
    {α : Type*} (encoding : BitEncoding α)
    (values : List α) (elementBound : ℕ)
    (hbound :
      ∀ value ∈ values,
        encoding.size value ≤ elementBound) :
    (listBitEncoding encoding).size values ≤
      2 * (values.length * (elementBound + 1) + 1) := by
  rw [listBitEncoding_size]
  exact
    Nat.mul_le_mul_left 2
      (listEncodingTokenCount_le
        encoding values elementBound hbound)

end Undec.Core.Holant
