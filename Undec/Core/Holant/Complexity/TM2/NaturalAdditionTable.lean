module

public import Undec.Core.Holant.Complexity.EncodingTransport
public import Undec.Core.Holant.Complexity.TM2.BinaryAdditionTable
public import Undec.Core.Holant.Complexity.TM2.NaturalAdditionRow

/-!
# Retained-offset addition over canonical natural tables

The nested raw row host is transported literally to one natural offset and
a list of natural rows.  Its semantic function is the pointwise operation
used to shift the second operand's `portFlag` table in raw diagram disjoint
union.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2NaturalAdditionTable

/-- Canonical public input encoding for one offset and one table of natural
rows. -/
abbrev inputEncoding :
    BitEncoding (ℕ × List (List ℕ)) :=
  prodBitEncoding natBitEncoding
    (listBitEncoding
      (listBitEncoding natBitEncoding))

/-- Canonical public output encoding for a table of natural rows. -/
abbrev outputEncoding :
    BitEncoding (List (List ℕ)) :=
  listBitEncoding
    (listBitEncoding natBitEncoding)

/-- Add one retained natural offset to every entry in every row. -/
def addOffsetTable
    (values : ℕ × List (List ℕ)) :
    List (List ℕ) :=
  values.2.map fun row =>
    row.map fun entry => values.1 + entry

/-- View a canonical natural table as the nested raw words consumed by the
generic retained-value host. -/
def encodeNaturalTable
    (values : ℕ × List (List ℕ)) :
    List Bool × List (List (List Bool)) :=
  (natBitEncoding.encode values.1,
    values.2.map
      (List.map natBitEncoding.encode))

/-- Encoding one canonical natural row as raw words preserves every bit of
its physical frame. -/
theorem encodeNaturalRow_encode
    (row : List ℕ) :
    TM2BinaryAdditionTable.rowEncoding.encode
        (row.map natBitEncoding.encode) =
      (listBitEncoding natBitEncoding).encode
        row :=
  listBitEncoding_encode_map_of_encode_eq
    natBitEncoding bitstringEncoding
    natBitEncoding.encode
    (fun value =>
      bitstringEncoding_encode
        (natBitEncoding.encode value))
    row

/-- The raw nested-host input obtained from canonical naturals is literally
the canonical public input word. -/
theorem encodeNaturalTable_input_encode
    (values : ℕ × List (List ℕ)) :
    TM2BinaryAdditionTable.inputEncoding.encode
        (encodeNaturalTable values) =
      inputEncoding.encode values := by
  rcases values with ⟨offset, rows⟩
  have htable :=
    listBitEncoding_encode_map_of_encode_eq
      (listBitEncoding natBitEncoding)
      TM2BinaryAdditionTable.rowEncoding
      (List.map natBitEncoding.encode)
      encodeNaturalRow_encode
      rows
  simp only [encodeNaturalTable,
    TM2BinaryAdditionTable.inputEncoding,
    TM2RetainedWordRow.inputEncoding,
    inputEncoding, prodBitEncoding_encode,
    bitstringEncoding_encode]
  rw [htable]

/-- Raw nested addition on canonical words is the nested pointwise
encoding of natural offset addition. -/
theorem addOffsetTableWords_encodeNat
    (values : ℕ × List (List ℕ)) :
    TM2BinaryAdditionTable.addOffsetTableWords
        (encodeNaturalTable values) =
      (addOffsetTable values).map
        (List.map natBitEncoding.encode) := by
  rcases values with ⟨offset, rows⟩
  simp only [
    TM2BinaryAdditionTable.addOffsetTableWords,
    TM2BinaryAdditionTable.addRowWords,
    TM2RetainedWordRow.mapWords,
    encodeNaturalTable, addOffsetTable,
    List.map_map]
  exact
    List.map_congr_left fun row _ =>
      TM2NaturalAdditionRow.addOffsetWords_encodeNat
        (offset, row)

/-- The raw output word is literally the canonical natural-table output
word. -/
theorem addOffsetTableWords_output_encode
    (values : ℕ × List (List ℕ)) :
    TM2BinaryAdditionTable.outputEncoding.encode
        (TM2BinaryAdditionTable.addOffsetTableWords
          (encodeNaturalTable values)) =
      outputEncoding.encode
        (addOffsetTable values) := by
  rw [addOffsetTableWords_encodeNat]
  exact
    listBitEncoding_encode_map_of_encode_eq
      (listBitEncoding natBitEncoding)
      TM2BinaryAdditionTable.rowEncoding
      (List.map natBitEncoding.encode)
      encodeNaturalRow_encode
      (addOffsetTable values)

/-- Canonical nested retained-offset addition has polynomial output size. -/
theorem addOffsetTable_polynomialOutputSize :
    PolynomialOutputSize
      inputEncoding outputEncoding
      addOffsetTable :=
  PolynomialOutputSize.transport_encoding
    encodeNaturalTable addOffsetTable
    encodeNaturalTable_input_encode
    addOffsetTableWords_output_encode
    TM2BinaryAdditionTable.addOffsetTableWords_polynomialOutputSize

/-- Canonical nested retained-offset addition is polynomial-time in genuine
encoded bit length. -/
theorem addOffsetTable_polytime :
    PolytimeComputable
      inputEncoding outputEncoding
      addOffsetTable :=
  PolytimeComputable.transport_encoding
    encodeNaturalTable addOffsetTable
    encodeNaturalTable_input_encode
    addOffsetTableWords_output_encode
    TM2BinaryAdditionTable.addOffsetTableWords_polytime

end Undec.Core.Holant.Complexity.TM2NaturalAdditionTable
