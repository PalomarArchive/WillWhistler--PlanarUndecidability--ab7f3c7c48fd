module

public import Undec.Core.Holant.Complexity.TM2.BinaryBoundaryRecord.Definition
public import Undec.Core.Holant.Complexity.TM2.BinaryShapeRecord.Representation

/-!
# Fixed boundary-record representation equations

This module exposes the precise byte-level contract consumed by the
fixed-record machine.  It contains no machine syntax and no complexity
claim.  A reviewer can therefore audit the routing format independently:

* each record field is one outer framed element;
* the first eight fields form a literal fixed prefix;
* the arbitrary port rows are the remaining outer list encoding; and
* the boundary-count field is a singleton inner row.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryBoundaryRecord

namespace RecordWords

/-- Compatibility spelling of the neutral physical field frame. -/
def fieldFrame (row : List (List Bool)) :
    List Bool :=
  framedListElement rowEncoding row

/-- Compatibility spelling of the neutral fixed prefix. -/
def fixedPrefix (record : RecordWords) :
    List Bool :=
  fieldFrame [record.flagCount] ++
    fieldFrame [record.vertexCount] ++
    fieldFrame [record.boundaryCount] ++
    fieldFrame [record.circles] ++
    fieldFrame record.attach ++
    fieldFrame record.pairing ++
    fieldFrame record.arity ++
    fieldFrame record.boundaryFlag

@[simp]
theorem fieldFrame_eq_payload
    (row : List (List Bool)) :
    fieldFrame row =
      framedListPayload
          (rowEncoding.encode row) ++
        [true, false] :=
  TM2BinaryShapeRecord.RecordWords.fieldFrame_eq_payload row

@[simp]
theorem fieldFrame_length
    (row : List (List Bool)) :
    (fieldFrame row).length =
      2 * (rowEncoding.size row + 1) := by
  exact
    TM2BinaryShapeRecord.RecordWords.fieldFrame_length row

/-- A scalar field is represented as a singleton inner row. -/
theorem singletonRow_encode
    (word : List Bool) :
    rowEncoding.encode [word] =
      framedListElement bitstringEncoding word ++
        [true, true] := by
  exact
    TM2BinaryShapeRecord.RecordWords.singletonRow_encode word

/-- Fixed physical suffix after all payload bits of the singleton
boundary-count field: inner separator `10`, inner finish `11`, then outer
separator `10`, each inner bit itself carried by an outer payload token. -/
def boundaryControlSuffix : List Bool :=
  framedListPayload [true, false, true, true] ++
    [true, false]

/-- Exact split used by the boundary-count scanner. -/
theorem singletonFieldFrame_eq
    (word : List Bool) :
    fieldFrame [word] =
      framedListPayload
          (framedListPayload word) ++
        boundaryControlSuffix := by
  simpa [boundaryControlSuffix,
    TM2BinaryShapeRecord.RecordWords.singletonControlSuffix] using
      TM2BinaryShapeRecord.RecordWords.singletonFieldFrame_eq word

/-- The boundary-control suffix contains exactly five outer tokens. -/
@[simp]
theorem boundaryControlSuffix_length :
    boundaryControlSuffix.length = 10 := by
  simp [boundaryControlSuffix]

/-- Complete record encoding split exactly after the eighth fixed field.
The suffix is itself the canonical outer encoding of all port rows, so it
already contains the one final `11` token. -/
theorem bitEncoding_encode_eq_fixedPrefix_append_tail
    (record : RecordWords) :
    bitEncoding.encode record =
      fixedPrefix record ++
        (listBitEncoding rowEncoding).encode
          record.portFlag := by
  exact
    TM2BinaryShapeRecord.RecordWords.bitEncoding_encode_eq_fixedPrefix_append_tail
      record

/-- The output record has the same literal field order, with only the
attachment and boundary-flag frames changed. -/
theorem reverseBoundary_fixedPrefix
    (record : RecordWords) :
    fixedPrefix record.reverseBoundary =
      fieldFrame [record.flagCount] ++
        fieldFrame [record.vertexCount] ++
        fieldFrame [record.boundaryCount] ++
        fieldFrame [record.circles] ++
        fieldFrame
          (TM2BinaryAttachmentRowMap.reflectAttachmentRowWords
            (record.boundaryCount, record.attach)) ++
        fieldFrame record.pairing ++
        fieldFrame record.arity ++
        fieldFrame record.boundaryFlag.reverse :=
  rfl

/-- Complete target word in the exact decomposition used by the final
machine-correctness theorem. -/
theorem reverseBoundary_encode_eq_fixedPrefix_append_tail
    (record : RecordWords) :
    bitEncoding.encode record.reverseBoundary =
      fixedPrefix record.reverseBoundary ++
        (listBitEncoding rowEncoding).encode
          record.portFlag := by
  rw [bitEncoding_encode_eq_fixedPrefix_append_tail]
  rfl

/-- The fixed prefix is an actual prefix of the public input word. -/
theorem fixedPrefix_length_le_size
    (record : RecordWords) :
    (fixedPrefix record).length ≤
      bitEncoding.size record := by
  exact
    TM2BinaryShapeRecord.RecordWords.fixedPrefix_length_le_size
      record

/-- The complete tail, including its final list token, is an actual suffix
of the public input word. -/
theorem tail_length_le_size
    (record : RecordWords) :
    ((listBitEncoding rowEncoding).encode
        record.portFlag).length ≤
      bitEncoding.size record := by
  exact
    TM2BinaryShapeRecord.RecordWords.tail_length_le_size
      record

end RecordWords

end Undec.Core.Holant.Complexity.TM2BinaryBoundaryRecord
