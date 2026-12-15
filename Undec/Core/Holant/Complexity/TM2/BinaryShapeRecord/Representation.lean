module

public import Undec.Core.Holant.Complexity.TM2.BinaryShapeRecord.Definition

/-!
# Neutral raw-word shape-record representation equations

This module exposes the byte-level contract shared by every fixed-record
runtime:

* each record field is one outer framed element;
* the first eight fields form a literal fixed prefix;
* the arbitrary port rows are the remaining outer list encoding; and
* every scalar field is a singleton inner row.

It contains no operation, machine syntax, or complexity claim.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryShapeRecord

namespace RecordWords

/-- Physical outer frame occupied by one row. -/
def fieldFrame (row : List (List Bool)) :
    List Bool :=
  framedListElement rowEncoding row

/-- Literal eight-field prefix of a serialised raw-word record. -/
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
  rfl

@[simp]
theorem fieldFrame_length
    (row : List (List Bool)) :
    (fieldFrame row).length =
      2 * (rowEncoding.size row + 1) := by
  simp [fieldFrame]

/-- A scalar field is represented as a singleton inner row. -/
theorem singletonRow_encode
    (word : List Bool) :
    rowEncoding.encode [word] =
      framedListElement bitstringEncoding word ++
        [true, true] := by
  rw [listBitEncoding_encode_cons,
    listBitEncoding_encode_nil]

/-- Fixed physical suffix after all payload bits of any singleton scalar
field: inner separator `10`, inner finish `11`, then outer separator `10`,
with every inner bit carried by an outer payload token. -/
def singletonControlSuffix : List Bool :=
  framedListPayload [true, false, true, true] ++
    [true, false]

/-- Exact physical split of a singleton scalar field. -/
theorem singletonFieldFrame_eq
    (word : List Bool) :
    fieldFrame [word] =
      framedListPayload
          (framedListPayload word) ++
        singletonControlSuffix := by
  rw [fieldFrame_eq_payload,
    singletonRow_encode]
  simp [singletonControlSuffix,
    framedListElement,
    List.append_assoc]

/-- A singleton field's fixed control suffix contains five outer tokens. -/
@[simp]
theorem singletonControlSuffix_length :
    singletonControlSuffix.length = 10 := by
  simp [singletonControlSuffix]

/-- Complete record encoding split exactly after the eighth fixed field.
The suffix is itself the canonical outer encoding of all port rows, so it
already contains the one final `11` token. -/
theorem bitEncoding_encode_eq_fixedPrefix_append_tail
    (record : RecordWords) :
    bitEncoding.encode record =
      fixedPrefix record ++
        (listBitEncoding rowEncoding).encode
          record.portFlag := by
  simp only [bitEncoding_encode, serialise,
    List.cons_append, List.nil_append,
    listBitEncoding_encode_cons, fixedPrefix,
    fieldFrame, List.append_assoc]

/-- The fixed prefix is an actual prefix of the public input word. -/
theorem fixedPrefix_length_le_size
    (record : RecordWords) :
    (fixedPrefix record).length ≤
      bitEncoding.size record := by
  rw [BitEncoding.size,
    bitEncoding_encode_eq_fixedPrefix_append_tail,
    List.length_append]
  omega

/-- The complete tail, including its final list token, is an actual suffix
of the public input word. -/
theorem tail_length_le_size
    (record : RecordWords) :
    ((listBitEncoding rowEncoding).encode
        record.portFlag).length ≤
      bitEncoding.size record := by
  rw [BitEncoding.size,
    bitEncoding_encode_eq_fixedPrefix_append_tail,
    List.length_append]
  omega

end RecordWords

end Undec.Core.Holant.Complexity.TM2BinaryShapeRecord
