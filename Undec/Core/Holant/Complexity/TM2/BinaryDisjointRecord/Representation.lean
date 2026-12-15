module

public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.Definition
public import Undec.Core.Holant.Complexity.TM2.BinaryShapeRecord.Representation

/-!
# Representation equations for raw-word disjoint union

This module exposes the exact byte-level contract consumed by the
two-record router. It contains no machine syntax or complexity claim.

The pair product frame is kept visible at the public input boundary.  Once
that frame is parsed, each component uses the common neutral eight-field
prefix plus arbitrary port-row suffix.  The target prefix names every
arithmetic and concatenation kernel literally.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord

namespace RecordWords

/-- Shared encoding of one raw-word row. -/
abbrev rowEncoding :
    BitEncoding (List (List Bool)) :=
  TM2BinaryShapeRecord.RecordWords.rowEncoding

/-- Shared physical frame occupied by one record field. -/
abbrev fieldFrame :
    List (List Bool) → List Bool :=
  TM2BinaryShapeRecord.RecordWords.fieldFrame

/-- Shared eight-field record prefix. -/
abbrev fixedPrefix :
    RecordWords → List Bool :=
  TM2BinaryShapeRecord.RecordWords.fixedPrefix

/-- Complete encoded port-row suffix, including the final outer `11`
token. -/
def tailEncoding
    (record : RecordWords) : List Bool :=
  (listBitEncoding rowEncoding).encode
    record.portFlag

/-- Complete encoded component word used inside the public pair. -/
def componentWord
    (record : RecordWords) : List Bool :=
  TM2BinaryShapeRecord.RecordWords.bitEncoding.encode
    record

/-- Every component word is its fixed prefix followed by its complete port
suffix. -/
theorem componentWord_eq
    (record : RecordWords) :
    componentWord record =
      fixedPrefix record ++
        tailEncoding record := by
  exact
    TM2BinaryShapeRecord.RecordWords.bitEncoding_encode_eq_fixedPrefix_append_tail
      record

/-- Exact public pair word before any router parsing. -/
theorem inputEncoding_encode
    (first second : RecordWords) :
    inputEncoding.encode (first, second) =
      productFirstFrame (componentWord first) ++
        componentWord second :=
  rfl

/-- The target fixed prefix names all eight output fields literally. -/
theorem disjointUnion_fixedPrefix
    (first second : RecordWords) :
    fixedPrefix (disjointUnion (first, second)) =
      fieldFrame
          [TM2BinaryAddition.sumWords false
            (first.flagCount, second.flagCount)] ++
        fieldFrame
          [TM2BinaryAddition.sumWords false
            (first.vertexCount, second.vertexCount)] ++
        fieldFrame
          [TM2BinaryAddition.sumWords false
            (first.boundaryCount,
              second.boundaryCount)] ++
        fieldFrame
          [TM2BinaryAddition.sumWords false
            (first.circles, second.circles)] ++
        fieldFrame
          (first.attach ++
            TM2BinaryAttachmentShiftRow.shiftRowWords
              ((first.vertexCount,
                  first.boundaryCount),
                second.attach)) ++
        fieldFrame
          (first.pairing ++
            TM2BinaryAdditionRow.addOffsetWords
              (first.flagCount,
                second.pairing)) ++
        fieldFrame
          (first.arity ++ second.arity) ++
        fieldFrame
          (first.boundaryFlag ++
            TM2BinaryAdditionRow.addOffsetWords
              (first.flagCount,
                second.boundaryFlag)) :=
  rfl

/-- Exact output word in fixed-prefix/port-suffix form. -/
theorem disjointUnion_encode_eq
    (first second : RecordWords) :
    TM2BinaryShapeRecord.RecordWords.bitEncoding.encode
        (disjointUnion (first, second)) =
      fixedPrefix (disjointUnion (first, second)) ++
        (listBitEncoding rowEncoding).encode
          (first.portFlag ++
            TM2BinaryAdditionTable.addOffsetTableWords
              (first.flagCount,
                second.portFlag)) := by
  rw [TM2BinaryShapeRecord.RecordWords.bitEncoding_encode_eq_fixedPrefix_append_tail]
  rfl

/-- Each complete component word fits inside the public pair input. -/
theorem firstComponent_length_le_inputSize
    (first second : RecordWords) :
    (componentWord first).length ≤
      inputEncoding.size (first, second) := by
  change
    TM2BinaryShapeRecord.RecordWords.bitEncoding.size
        first ≤
      inputEncoding.size (first, second)
  simp only [inputEncoding, prodBitEncoding_size]
  omega

theorem secondComponent_length_le_inputSize
    (first second : RecordWords) :
    (componentWord second).length ≤
      inputEncoding.size (first, second) := by
  change
    TM2BinaryShapeRecord.RecordWords.bitEncoding.size
        second ≤
      inputEncoding.size (first, second)
  simp only [inputEncoding, prodBitEncoding_size]
  omega

end RecordWords

end Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord
