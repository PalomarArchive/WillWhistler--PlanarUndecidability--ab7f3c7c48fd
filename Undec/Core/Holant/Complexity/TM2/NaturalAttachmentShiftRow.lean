module

public import Undec.Core.Holant.Complexity.EncodingTransport
public import Undec.Core.Holant.Complexity.TM2.BinaryAttachmentShiftRow
public import Undec.Core.Holant.Complexity.TM2.NaturalAttachmentShift
public import Undec.Core.Holant.Diagram.RawDisjoint

/-!
# Disjoint-union attachment shifting over canonical natural rows

The raw retained-offset-pair row machine is transported literally to two
canonical natural offsets and a canonical natural attachment row.  Its
semantic function is exactly the pointwise `RawShapeCode.shiftAttachment`
appearing in raw diagram disjoint union.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2NaturalAttachmentShiftRow

/-- Canonical public input encoding for two offsets and one attachment
row. -/
abbrev inputEncoding :
    BitEncoding ((ℕ × ℕ) × List ℕ) :=
  prodBitEncoding
    (prodBitEncoding natBitEncoding natBitEncoding)
    (listBitEncoding natBitEncoding)

/-- Canonical public output encoding for an attachment row. -/
abbrev outputEncoding :
    BitEncoding (List ℕ) :=
  listBitEncoding natBitEncoding

/-- Shift every attachment by its tag-selected disjoint-union offset. -/
def shiftAttachmentRow
    (values : (ℕ × ℕ) × List ℕ) : List ℕ :=
  values.2.map
    (Undec.Core.Holant.Diagram.RawShapeCode.shiftAttachment
      values.1.1 values.1.2)

/-- View a canonical offset pair and natural row as the arbitrary raw words
consumed by the generic retained-value host. -/
def encodeNaturalRow
    (values : (ℕ × ℕ) × List ℕ) :
    TM2BinaryAttachmentShift.OffsetWords ×
      List (List Bool) :=
  ((natBitEncoding.encode values.1.1,
      natBitEncoding.encode values.1.2),
    values.2.map natBitEncoding.encode)

/-- The raw host input obtained from canonical naturals is literally the
canonical public input word. -/
theorem encodeNaturalRow_input_encode
    (values : (ℕ × ℕ) × List ℕ) :
    TM2BinaryAttachmentShiftRow.inputEncoding.encode
        (encodeNaturalRow values) =
      inputEncoding.encode values := by
  rcases values with ⟨⟨vertex, boundary⟩, entries⟩
  have hlist :=
    listBitEncoding_encode_map_of_encode_eq
      natBitEncoding bitstringEncoding
      natBitEncoding.encode
      (fun value =>
        bitstringEncoding_encode
          (natBitEncoding.encode value))
      entries
  simp only [encodeNaturalRow,
    TM2BinaryAttachmentShiftRow.inputEncoding,
    TM2RetainedWordRow.inputEncoding,
    TM2BinaryAttachmentShift.offsetEncoding,
    inputEncoding, prodBitEncoding_encode,
    bitstringEncoding_encode]
  rw [hlist]

/-- Raw row shifting on canonical words is the pointwise canonical encoding
of literal raw disjoint-union attachment shifting. -/
theorem shiftRowWords_encodeNat
    (values : (ℕ × ℕ) × List ℕ) :
    TM2BinaryAttachmentShiftRow.shiftRowWords
        (encodeNaturalRow values) =
      (shiftAttachmentRow values).map
        natBitEncoding.encode := by
  rcases values with ⟨⟨vertex, boundary⟩, entries⟩
  simp only [
    TM2BinaryAttachmentShiftRow.shiftRowWords,
    TM2BinaryAttachmentShiftRow.shiftEntry,
    TM2RetainedWordRow.mapWords,
    encodeNaturalRow, shiftAttachmentRow,
    List.map_map]
  exact
    List.map_congr_left fun entry _ =>
      TM2NaturalAttachmentShift.shiftWords_encodeNat
        vertex boundary entry

/-- The raw output word is literally the canonical natural-row output
word. -/
theorem shiftRowWords_output_encode
    (values : (ℕ × ℕ) × List ℕ) :
    TM2BinaryAttachmentShiftRow.outputEncoding.encode
        (TM2BinaryAttachmentShiftRow.shiftRowWords
          (encodeNaturalRow values)) =
      outputEncoding.encode
        (shiftAttachmentRow values) := by
  rw [shiftRowWords_encodeNat]
  exact
    listBitEncoding_encode_map_of_encode_eq
      natBitEncoding bitstringEncoding
      natBitEncoding.encode
      (fun value =>
        bitstringEncoding_encode
          (natBitEncoding.encode value))
      (shiftAttachmentRow values)

/-- Canonical disjoint-union attachment-row shifting has polynomial output
growth. -/
theorem shiftAttachmentRow_polynomialOutputSize :
    PolynomialOutputSize
      inputEncoding outputEncoding
      shiftAttachmentRow :=
  PolynomialOutputSize.transport_encoding
    encodeNaturalRow shiftAttachmentRow
    encodeNaturalRow_input_encode
    shiftRowWords_output_encode
    TM2BinaryAttachmentShiftRow.shiftRowWords_polynomialOutputSize

/-- Canonical disjoint-union attachment-row shifting is polynomial-time in
genuine encoded bit length. -/
theorem shiftAttachmentRow_polytime :
    PolytimeComputable
      inputEncoding outputEncoding
      shiftAttachmentRow :=
  PolytimeComputable.transport_encoding
    encodeNaturalRow shiftAttachmentRow
    encodeNaturalRow_input_encode
    shiftRowWords_output_encode
    TM2BinaryAttachmentShiftRow.shiftRowWords_polytime

end Undec.Core.Holant.Complexity.TM2NaturalAttachmentShiftRow
