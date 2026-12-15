module

public import Undec.Core.Holant.Complexity.TM2.BinaryShapeRecord.Definition
public import Undec.Core.Holant.Diagram.RawEncoding

/-!
# Representation bridge for raw shape records

Every standard-bit raw diagram runtime works first on the neutral
`TM2BinaryShapeRecord.RecordWords` representation and is then transported to
canonical natural payloads.  This module owns that operation-independent
bridge once:

* each natural row is replaced pointwise by canonical binary words;
* all nine fields are assembled into the neutral word record; and
* both the serialisation and complete public bit encoding are literally
  unchanged.

No diagram operation, machine, or asymptotic theorem is imported here.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.RawShapeCode

/-- Encode one natural table row as canonical raw Boolean words. -/
def encodeRecordRow
    (row : List ℕ) : List (List Bool) :=
  row.map natBitEncoding.encode

/-- Representation-identical Boolean-word view of a raw shape record. -/
def recordWords
    (code : RawShapeCode) :
    Complexity.TM2BinaryShapeRecord.RecordWords where
  flagCount := natBitEncoding.encode code.flagCount
  vertexCount := natBitEncoding.encode code.vertexCount
  boundaryCount := natBitEncoding.encode code.boundaryCount
  circles := natBitEncoding.encode code.circles
  attach := encodeRecordRow code.attach
  pairing := encodeRecordRow code.pairing
  arity := encodeRecordRow code.arity
  boundaryFlag := encodeRecordRow code.boundaryFlag
  portFlag := code.portFlag.map encodeRecordRow

/-- The word-record serialisation is exactly the pointwise encoded natural
serialisation. -/
theorem recordWords_serialise
    (code : RawShapeCode) :
    Complexity.TM2BinaryShapeRecord.RecordWords.serialise
        (recordWords code) =
      code.serialise.map encodeRecordRow := by
  simp [recordWords, encodeRecordRow,
    Complexity.TM2BinaryShapeRecord.RecordWords.serialise,
    serialise]

/-- Encoding one canonical natural row as raw words preserves every bit of
its physical frame. -/
theorem encodeRecordRow_encode
    (row : List ℕ) :
    Complexity.TM2BinaryShapeRecord.RecordWords.rowEncoding.encode
        (encodeRecordRow row) =
      (listBitEncoding natBitEncoding).encode row :=
  listBitEncoding_encode_map_of_encode_eq
    natBitEncoding bitstringEncoding
    natBitEncoding.encode
    (fun value =>
      bitstringEncoding_encode
        (natBitEncoding.encode value))
    row

/-- Reinterpreting every canonical natural as its Boolean word changes no
bit of the complete raw-shape encoding. -/
theorem recordWords_encode
    (code : RawShapeCode) :
    Complexity.TM2BinaryShapeRecord.RecordWords.bitEncoding.encode
        (recordWords code) =
      bitEncoding.encode code := by
  have outerEncode :=
    listBitEncoding_encode_map_of_encode_eq
      (listBitEncoding natBitEncoding)
      Complexity.TM2BinaryShapeRecord.RecordWords.rowEncoding
      encodeRecordRow
      encodeRecordRow_encode
      code.serialise
  rw [Complexity.TM2BinaryShapeRecord.RecordWords.bitEncoding_encode,
    recordWords_serialise, bitEncoding_encode]
  exact outerEncode

end Undec.Core.Holant.Diagram.RawShapeCode
