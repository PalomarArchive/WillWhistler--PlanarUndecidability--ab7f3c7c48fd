module

public import Undec.Core.Holant.Complexity.EncodingTransport
public import Undec.Core.Holant.Complexity.TM2.BinaryAdditionRow

/-!
# Retained-offset addition over canonical natural rows

The raw retained-value host is specialised to one natural offset and a list
of natural labels.  Canonical natural encodings are literally the raw words
consumed and emitted by the host, so both the standard machine and its
polynomial bound transport unchanged.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2NaturalAdditionRow

/-- Canonical public input encoding for one offset and one natural row. -/
abbrev inputEncoding :
    BitEncoding (ℕ × List ℕ) :=
  prodBitEncoding natBitEncoding
    (listBitEncoding natBitEncoding)

/-- Canonical public output encoding for a natural row. -/
abbrev outputEncoding :
    BitEncoding (List ℕ) :=
  listBitEncoding natBitEncoding

/-- Add one retained natural offset to every row entry. -/
def addOffset
    (values : ℕ × List ℕ) : List ℕ :=
  values.2.map fun entry =>
    values.1 + entry

/-- View a canonical natural row as the raw words consumed by the generic
host. -/
def encodeNaturalRow
    (values : ℕ × List ℕ) :
    List Bool × List (List Bool) :=
  (natBitEncoding.encode values.1,
    values.2.map natBitEncoding.encode)

/-- The raw host input obtained from canonical naturals is literally the
canonical public input word. -/
theorem encodeNaturalRow_input_encode
    (values : ℕ × List ℕ) :
    (TM2RetainedWordRow.inputEncoding
      bitstringEncoding bitstringEncoding).encode
        (encodeNaturalRow values) =
      inputEncoding.encode values := by
  rcases values with ⟨offset, entries⟩
  have hlist :=
    listBitEncoding_encode_map_of_encode_eq
      natBitEncoding bitstringEncoding
      natBitEncoding.encode
      (fun value =>
        bitstringEncoding_encode
          (natBitEncoding.encode value))
      entries
  simp only [encodeNaturalRow,
    TM2RetainedWordRow.inputEncoding,
    inputEncoding, prodBitEncoding_encode,
    bitstringEncoding_encode]
  rw [hlist]

/-- Raw row addition on canonical words is the pointwise encoding of
natural offset addition. -/
theorem addOffsetWords_encodeNat
    (values : ℕ × List ℕ) :
    TM2BinaryAdditionRow.addOffsetWords
        (encodeNaturalRow values) =
      (addOffset values).map
        natBitEncoding.encode := by
  rcases values with ⟨offset, entries⟩
  simp only [TM2BinaryAdditionRow.addOffsetWords,
    TM2BinaryAdditionRow.addWords,
    TM2RetainedWordRow.mapWords,
    encodeNaturalRow, addOffset, List.map_map,
    TM2BinaryAddition.sumWords]
  exact
    List.map_congr_left fun entry _ => by
      simpa using
        (binarySumWords_encodeNat
          false offset entry)

/-- The raw output word is literally the canonical natural-row output
word. -/
theorem addOffsetWords_output_encode
    (values : ℕ × List ℕ) :
    (TM2RetainedWordRow.outputEncoding
      bitstringEncoding).encode
        (TM2BinaryAdditionRow.addOffsetWords
          (encodeNaturalRow values)) =
      outputEncoding.encode
        (addOffset values) := by
  rw [addOffsetWords_encodeNat]
  exact
    listBitEncoding_encode_map_of_encode_eq
      natBitEncoding bitstringEncoding
      natBitEncoding.encode
      (fun value =>
        bitstringEncoding_encode
          (natBitEncoding.encode value))
      (addOffset values)

/-- Canonical retained-offset row addition has polynomial output size. -/
theorem addOffset_polynomialOutputSize :
    PolynomialOutputSize
      inputEncoding outputEncoding addOffset :=
  PolynomialOutputSize.transport_encoding
    encodeNaturalRow addOffset
    encodeNaturalRow_input_encode
    addOffsetWords_output_encode
    TM2BinaryAdditionRow.addOffsetWords_polynomialOutputSize

/-- Canonical retained-offset row addition is polynomial-time in genuine
encoded bit length. -/
theorem addOffset_polytime :
    PolytimeComputable
      inputEncoding outputEncoding addOffset :=
  PolytimeComputable.transport_encoding
    encodeNaturalRow addOffset
    encodeNaturalRow_input_encode
    addOffsetWords_output_encode
    TM2BinaryAdditionRow.addOffsetWords_polytime

end Undec.Core.Holant.Complexity.TM2NaturalAdditionRow
