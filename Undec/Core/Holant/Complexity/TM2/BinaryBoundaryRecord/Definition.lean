module

public import Undec.Core.Holant.Complexity.TM2.BinaryAttachmentRowMap
public import Undec.Core.Holant.Complexity.TM2.BinaryShapeRecord.Definition

/-!
# Raw-word boundary-reversal transformation

This module defines boundary reversal on the neutral Boolean-word shape
record.  It preserves the former boundary-specific representation names as
compatibility aliases, while ownership of the common nine-field record and
its encoding lives in `TM2BinaryShapeRecord`.

The transformation changes only the attachment and boundary rows.  It
remains below the diagram layer, so its finite machine can be audited without
importing diagram semantics, parsing, or topology.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryBoundaryRecord

/-- Compatibility name for the neutral raw-word shape record. -/
abbrev RecordWords :=
  TM2BinaryShapeRecord.RecordWords

namespace RecordWords

/-- Compatibility alias for the neutral row encoding. -/
abbrev rowEncoding : BitEncoding (List (List Bool)) :=
  TM2BinaryShapeRecord.RecordWords.rowEncoding

/-- Compatibility alias for neutral fixed-field serialisation. -/
def serialise (record : RecordWords) :
    List (List (List Bool)) :=
  [[record.flagCount], [record.vertexCount],
    [record.boundaryCount], [record.circles],
    record.attach, record.pairing, record.arity,
    record.boundaryFlag] ++ record.portFlag

/-- The compatibility serialisation is literally the neutral
serialisation. -/
@[simp]
theorem serialise_eq_neutral (record : RecordWords) :
    serialise record =
      TM2BinaryShapeRecord.RecordWords.serialise record :=
  rfl

/-- Compatibility alias for neutral fixed-field parsing. -/
abbrev deserialise :
    List (List (List Bool)) → Option RecordWords :=
  TM2BinaryShapeRecord.RecordWords.deserialise

/-- Compatibility form of the neutral record round-trip theorem. -/
@[simp]
theorem deserialise_serialise (record : RecordWords) :
    deserialise record.serialise = some record := by
  simp

/-- Compatibility alias for the neutral complete record encoding. -/
abbrev bitEncoding : BitEncoding RecordWords :=
  TM2BinaryShapeRecord.RecordWords.bitEncoding

/-- Compatibility form of the neutral encoding equation. -/
@[simp]
theorem bitEncoding_encode (record : RecordWords) :
    bitEncoding.encode record =
      (listBitEncoding rowEncoding).encode
        record.serialise :=
  by
    simp

/-- Raw-word boundary reversal: map attachments under the retained boundary
word and reverse the boundary row, copying every other field literally. -/
def reverseBoundary (record : RecordWords) :
    RecordWords where
  flagCount := record.flagCount
  vertexCount := record.vertexCount
  boundaryCount := record.boundaryCount
  circles := record.circles
  attach :=
    TM2BinaryAttachmentRowMap.reflectAttachmentRowWords
      (record.boundaryCount, record.attach)
  pairing := record.pairing
  arity := record.arity
  boundaryFlag := record.boundaryFlag.reverse
  portFlag := record.portFlag

@[simp]
theorem reverseBoundary_flagCount
    (record : RecordWords) :
    record.reverseBoundary.flagCount =
      record.flagCount :=
  rfl

@[simp]
theorem reverseBoundary_vertexCount
    (record : RecordWords) :
    record.reverseBoundary.vertexCount =
      record.vertexCount :=
  rfl

@[simp]
theorem reverseBoundary_boundaryCount
    (record : RecordWords) :
    record.reverseBoundary.boundaryCount =
      record.boundaryCount :=
  rfl

@[simp]
theorem reverseBoundary_circles
    (record : RecordWords) :
    record.reverseBoundary.circles =
      record.circles :=
  rfl

@[simp]
theorem reverseBoundary_attach
    (record : RecordWords) :
    record.reverseBoundary.attach =
      TM2BinaryAttachmentRowMap.reflectAttachmentRowWords
        (record.boundaryCount, record.attach) :=
  rfl

@[simp]
theorem reverseBoundary_pairing
    (record : RecordWords) :
    record.reverseBoundary.pairing =
      record.pairing :=
  rfl

@[simp]
theorem reverseBoundary_arity
    (record : RecordWords) :
    record.reverseBoundary.arity =
      record.arity :=
  rfl

@[simp]
theorem reverseBoundary_boundaryFlag
    (record : RecordWords) :
    record.reverseBoundary.boundaryFlag =
      record.boundaryFlag.reverse :=
  rfl

@[simp]
theorem reverseBoundary_portFlag
    (record : RecordWords) :
    record.reverseBoundary.portFlag =
      record.portFlag :=
  rfl

end RecordWords

end Undec.Core.Holant.Complexity.TM2BinaryBoundaryRecord
