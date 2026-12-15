module

public import Undec.Core.Holant.Complexity.TM2.BinaryShapeRecord.Definition
public import Undec.Core.Holant.Encoding.IndexRemoval
public import Undec.Core.Holant.Encoding.Natural
public import Undec.Core.Holant.Encoding.Product
public import Mathlib.Data.List.GetD
public import Mathlib.Data.List.Indexes

/-!
# Raw-word specification for diagram vertex excision

This module freezes the total Boolean-word transformation implemented by the
vertex-excision record router. Arithmetic and indexing interpret arbitrary
little-endian words by `littleEndianValue`; changed numeric fields are
emitted canonically. An odd attachment word is retained literally.

The requested vertex is used only as a comparison key for physical list
scans. The specification is total on malformed words, malformed row shapes,
and out-of-range indices. It contains no router syntax or complexity claim.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryVertexExcisionRecord

open Undec.Core.Holant.Encoding.IndexRemoval

/-- Compatibility name for the operation-neutral raw-word shape record. -/
abbrev RecordWords :=
  TM2BinaryShapeRecord.RecordWords

/-- Word-level input: one complete record and one arbitrary little-endian
requested vertex word. -/
abbrev InputWords :=
  RecordWords × List Bool

/-- Exact public raw-word encoding used by the eventual record router. -/
abbrev inputEncoding : BitEncoding InputWords :=
  prodBitEncoding
    TM2BinaryShapeRecord.RecordWords.bitEncoding
    bitstringEncoding

namespace RecordWords

/-- Selected encoded port row, defaulting to the empty row when the decoded
requested vertex lies beyond the physically stored port table. -/
def vertexPortRow
    (record : RecordWords) (removedVertex : List Bool) :
    List (List Bool) :=
  record.portFlag.getD
    (littleEndianValue removedVertex) []

/-- Total word-level transformation of one indexed attachment.

Even words name vertices through their tails. A removed-vertex attachment
is redirected to the old boundary followed by its first position in the
selected port row. A surviving vertex index is compressed by one exactly
when it lies above the removed index. Odd words are copied literally. -/
def exciseAttachment
    (record : RecordWords)
    (removedVertex : List Bool)
    (flag : ℕ)
    (entry : List Bool) :
    List Bool :=
  if littleEndianValue entry % 2 = 0 then
    if littleEndianValue entry / 2 =
        littleEndianValue removedVertex then
      natBitEncoding.encode
        (2 *
            (littleEndianValue record.boundaryCount +
              (record.vertexPortRow removedVertex).idxOf
                (natBitEncoding.encode flag)) +
          1)
    else
      natBitEncoding.encode
        (2 *
          compressOne
            (littleEndianValue removedVertex)
            (littleEndianValue entry / 2))
  else
    entry

/-- Canonical arbitrary-word vertex excision. All traversals implicit in
this semantic definition range over physically stored lists. -/
def exciseVertex
    (input : InputWords) :
    RecordWords :=
  let record := input.1
  let removedVertex := input.2
  let removedPorts :=
    record.vertexPortRow removedVertex
  { flagCount := record.flagCount
    vertexCount :=
      natBitEncoding.encode
        (littleEndianValue record.vertexCount - 1)
    boundaryCount :=
      natBitEncoding.encode
        (littleEndianValue record.boundaryCount +
          removedPorts.length)
    circles := record.circles
    attach :=
      record.attach.mapIdx
        (record.exciseAttachment removedVertex)
    pairing := record.pairing
    arity :=
      eraseOne record.arity
        (littleEndianValue removedVertex)
    boundaryFlag :=
      record.boundaryFlag ++ removedPorts
    portFlag :=
      eraseOne record.portFlag
        (littleEndianValue removedVertex) }

@[simp]
theorem exciseVertex_flagCount
    (record : RecordWords) (removedVertex : List Bool) :
    (exciseVertex (record, removedVertex)).flagCount =
      record.flagCount :=
  rfl

@[simp]
theorem exciseVertex_vertexCount
    (record : RecordWords) (removedVertex : List Bool) :
    (exciseVertex (record, removedVertex)).vertexCount =
      natBitEncoding.encode
        (littleEndianValue record.vertexCount - 1) :=
  rfl

@[simp]
theorem exciseVertex_boundaryCount
    (record : RecordWords) (removedVertex : List Bool) :
    (exciseVertex (record, removedVertex)).boundaryCount =
      natBitEncoding.encode
        (littleEndianValue record.boundaryCount +
          (record.vertexPortRow removedVertex).length) :=
  rfl

@[simp]
theorem exciseVertex_circles
    (record : RecordWords) (removedVertex : List Bool) :
    (exciseVertex (record, removedVertex)).circles =
      record.circles :=
  rfl

@[simp]
theorem exciseVertex_attach
    (record : RecordWords) (removedVertex : List Bool) :
    (exciseVertex (record, removedVertex)).attach =
      record.attach.mapIdx
        (record.exciseAttachment removedVertex) :=
  rfl

@[simp]
theorem exciseVertex_pairing
    (record : RecordWords) (removedVertex : List Bool) :
    (exciseVertex (record, removedVertex)).pairing =
      record.pairing :=
  rfl

@[simp]
theorem exciseVertex_arity
    (record : RecordWords) (removedVertex : List Bool) :
    (exciseVertex (record, removedVertex)).arity =
      eraseOne record.arity
        (littleEndianValue removedVertex) :=
  rfl

@[simp]
theorem exciseVertex_boundaryFlag
    (record : RecordWords) (removedVertex : List Bool) :
    (exciseVertex (record, removedVertex)).boundaryFlag =
      record.boundaryFlag ++
        record.vertexPortRow removedVertex :=
  rfl

@[simp]
theorem exciseVertex_portFlag
    (record : RecordWords) (removedVertex : List Bool) :
    (exciseVertex (record, removedVertex)).portFlag =
      eraseOne record.portFlag
        (littleEndianValue removedVertex) :=
  rfl

end RecordWords

end Undec.Core.Holant.Complexity.TM2BinaryVertexExcisionRecord
