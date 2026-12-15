module

public import Undec.Core.Holant.Complexity.EncodingTransport
public import Undec.Core.Holant.Complexity.TM2.BinaryAttachmentRowMap
public import Undec.Core.Holant.Complexity.TM2.NaturalAttachmentReflection

/-!
# Shared-bound attachment rows over canonical binary naturals

This module specialises the order-preserving raw-word row map to a boundary
count and a list of natural-number attachment labels.  The raw and canonical
inputs are literally the same bitstrings, so the completed composed machine
and its time polynomial are transported unchanged.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2NaturalAttachmentRow

/-- Canonical public input encoding for one boundary count and one
attachment row. -/
abbrev inputEncoding :
    BitEncoding (ℕ × List ℕ) :=
  prodBitEncoding natBitEncoding
    (listBitEncoding natBitEncoding)

/-- Canonical public output encoding for an attachment row. -/
abbrev outputEncoding :
    BitEncoding (List ℕ) :=
  listBitEncoding natBitEncoding

/-- Pointwise attachment reflection under one shared natural boundary
count. -/
def reflectAttachmentRow
    (values : ℕ × List ℕ) : List ℕ :=
  values.2.map fun entry =>
    TM2NaturalAttachmentReflection.reflectAttachment
      (values.1, entry)

/-- View a canonical natural row as the raw words consumed by the shared
host. -/
def encodeNaturalRow
    (values : ℕ × List ℕ) :
    List Bool × List (List Bool) :=
  (natBitEncoding.encode values.1,
    values.2.map natBitEncoding.encode)

/-- The raw row input obtained from canonical naturals is literally the
canonical public input word. -/
theorem encodeNaturalRow_input_encode
    (values : ℕ × List ℕ) :
    TM2BinaryAttachmentRow.inputEncoding.encode
        (encodeNaturalRow values) =
      inputEncoding.encode values := by
  rcases values with ⟨boundaryCount, entries⟩
  have hlist :=
    listBitEncoding_encode_map_of_encode_eq
      natBitEncoding bitstringEncoding
      natBitEncoding.encode
      (fun value =>
        bitstringEncoding_encode
          (natBitEncoding.encode value))
      entries
  simp only [encodeNaturalRow,
    TM2BinaryAttachmentRow.inputEncoding,
    inputEncoding,
    prodBitEncoding_encode,
    bitstringEncoding_encode]
  rw [hlist]

/-- The raw map on canonical words is the pointwise encoding of natural
attachment reflection. -/
theorem reflectAttachmentRowWords_encodeNat
    (values : ℕ × List ℕ) :
    TM2BinaryAttachmentRowMap.reflectAttachmentRowWords
        (encodeNaturalRow values) =
      (reflectAttachmentRow values).map
        natBitEncoding.encode := by
  rcases values with ⟨boundaryCount, entries⟩
  simp only [TM2BinaryAttachmentRowMap.reflectAttachmentRowWords,
    encodeNaturalRow, reflectAttachmentRow,
    TM2BinaryAttachmentRow.reflectedEntry,
    List.map_map]
  exact
    List.map_congr_left fun entry _ =>
      TM2NaturalAttachmentReflection.attachmentReflectionWords_encodeNat
        boundaryCount entry

/-- The raw output word is literally the canonical natural-row output
word. -/
theorem reflectAttachmentRowWords_output_encode
    (values : ℕ × List ℕ) :
    TM2BinaryAttachmentRow.outputEncoding.encode
        (TM2BinaryAttachmentRowMap.reflectAttachmentRowWords
            (encodeNaturalRow values)) =
      outputEncoding.encode
        (reflectAttachmentRow values) := by
  rw [reflectAttachmentRowWords_encodeNat]
  exact
    listBitEncoding_encode_map_of_encode_eq
      natBitEncoding bitstringEncoding
      natBitEncoding.encode
      (fun value =>
        bitstringEncoding_encode
          (natBitEncoding.encode value))
      (reflectAttachmentRow values)

/-- Canonical attachment-row reflection has polynomial output size. -/
theorem reflectAttachmentRow_polynomialOutputSize :
    PolynomialOutputSize
      inputEncoding outputEncoding
      reflectAttachmentRow :=
  PolynomialOutputSize.transport_encoding
    encodeNaturalRow reflectAttachmentRow
    encodeNaturalRow_input_encode
    reflectAttachmentRowWords_output_encode
    TM2BinaryAttachmentRowMap.reflectAttachmentRowWords_polynomialOutputSize

/-- Canonical attachment-row reflection is polynomial-time in genuine
encoded bit length. -/
theorem reflectAttachmentRow_polytime :
    PolytimeComputable
      inputEncoding outputEncoding
      reflectAttachmentRow :=
  PolytimeComputable.transport_encoding
    encodeNaturalRow reflectAttachmentRow
    encodeNaturalRow_input_encode
    reflectAttachmentRowWords_output_encode
    TM2BinaryAttachmentRowMap.reflectAttachmentRowWords_polytime

end Undec.Core.Holant.Complexity.TM2NaturalAttachmentRow
