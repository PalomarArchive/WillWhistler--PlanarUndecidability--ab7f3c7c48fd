module

public import Undec.Core.Holant.Complexity.TM2.BinaryAddition
public import Undec.Core.Holant.Complexity.TM2.BinaryAdditionRow
public import Undec.Core.Holant.Complexity.TM2.BinaryAdditionTable
public import Undec.Core.Holant.Complexity.TM2.BinaryAttachmentShiftRow
public import Undec.Core.Holant.Complexity.TM2.BinaryShapeRecord.Definition

/-!
# Raw-word specification for diagram disjoint union

This module freezes the exact Boolean-word transformation to be implemented
by the two-record router.  It contains no router syntax or complexity claim.
Every arithmetic field delegates to an independently audited raw-word
kernel, while concatenation is stated literally.

The specification is total on arbitrary words and arbitrary row shapes.
Canonical-natural correspondence is proved separately in the diagram layer.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord

/-- Compatibility name for the operation-neutral raw-word shape record. -/
abbrev RecordWords :=
  TM2BinaryShapeRecord.RecordWords

/-- Public raw input encoding for two complete word records. -/
abbrev inputEncoding :
    BitEncoding (RecordWords × RecordWords) :=
  prodBitEncoding
    TM2BinaryShapeRecord.RecordWords.bitEncoding
    TM2BinaryShapeRecord.RecordWords.bitEncoding

namespace RecordWords

/-- Canonical raw-word disjoint union.  The first operand occupies every
initial index segment and the second operand is shifted into the following
segments. -/
def disjointUnion
    (records : RecordWords × RecordWords) :
    RecordWords :=
  let first := records.1
  let second := records.2
  { flagCount :=
      TM2BinaryAddition.sumWords false
        (first.flagCount, second.flagCount)
    vertexCount :=
      TM2BinaryAddition.sumWords false
        (first.vertexCount, second.vertexCount)
    boundaryCount :=
      TM2BinaryAddition.sumWords false
        (first.boundaryCount, second.boundaryCount)
    circles :=
      TM2BinaryAddition.sumWords false
        (first.circles, second.circles)
    attach :=
      first.attach ++
        TM2BinaryAttachmentShiftRow.shiftRowWords
          ((first.vertexCount, first.boundaryCount),
            second.attach)
    pairing :=
      first.pairing ++
        TM2BinaryAdditionRow.addOffsetWords
          (first.flagCount, second.pairing)
    arity :=
      first.arity ++ second.arity
    boundaryFlag :=
      first.boundaryFlag ++
        TM2BinaryAdditionRow.addOffsetWords
          (first.flagCount, second.boundaryFlag)
    portFlag :=
      first.portFlag ++
        TM2BinaryAdditionTable.addOffsetTableWords
          (first.flagCount, second.portFlag) }

@[simp]
theorem disjointUnion_flagCount
    (first second : RecordWords) :
    (disjointUnion (first, second)).flagCount =
      TM2BinaryAddition.sumWords false
        (first.flagCount, second.flagCount) :=
  rfl

@[simp]
theorem disjointUnion_vertexCount
    (first second : RecordWords) :
    (disjointUnion (first, second)).vertexCount =
      TM2BinaryAddition.sumWords false
        (first.vertexCount, second.vertexCount) :=
  rfl

@[simp]
theorem disjointUnion_boundaryCount
    (first second : RecordWords) :
    (disjointUnion (first, second)).boundaryCount =
      TM2BinaryAddition.sumWords false
        (first.boundaryCount, second.boundaryCount) :=
  rfl

@[simp]
theorem disjointUnion_circles
    (first second : RecordWords) :
    (disjointUnion (first, second)).circles =
      TM2BinaryAddition.sumWords false
        (first.circles, second.circles) :=
  rfl

@[simp]
theorem disjointUnion_attach
    (first second : RecordWords) :
    (disjointUnion (first, second)).attach =
      first.attach ++
        TM2BinaryAttachmentShiftRow.shiftRowWords
          ((first.vertexCount, first.boundaryCount),
            second.attach) :=
  rfl

@[simp]
theorem disjointUnion_pairing
    (first second : RecordWords) :
    (disjointUnion (first, second)).pairing =
      first.pairing ++
        TM2BinaryAdditionRow.addOffsetWords
          (first.flagCount, second.pairing) :=
  rfl

@[simp]
theorem disjointUnion_arity
    (first second : RecordWords) :
    (disjointUnion (first, second)).arity =
      first.arity ++ second.arity :=
  rfl

@[simp]
theorem disjointUnion_boundaryFlag
    (first second : RecordWords) :
    (disjointUnion (first, second)).boundaryFlag =
      first.boundaryFlag ++
        TM2BinaryAdditionRow.addOffsetWords
          (first.flagCount, second.boundaryFlag) :=
  rfl

@[simp]
theorem disjointUnion_portFlag
    (first second : RecordWords) :
    (disjointUnion (first, second)).portFlag =
      first.portFlag ++
        TM2BinaryAdditionTable.addOffsetTableWords
          (first.flagCount, second.portFlag) :=
  rfl

end RecordWords

end Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord
