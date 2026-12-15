module

public import Undec.Core.Holant.Complexity.TM2.BinaryVertexExcisionRecord.AttachmentRow
public import Undec.Core.Holant.Complexity.Structured.Constant
public import Undec.Core.Holant.Complexity.Structured.FramedListSelect
public import Undec.Core.Holant.Complexity.Structured.ProductRouting
public import Undec.Core.Holant.Complexity.EncodingTransport

/-!
# Finite extraction of raw shape-record fields

The record encoding is literally a framed list of rows: eight fixed fields
followed by the port table.  This file reinterprets those bytes as the
ordinary nested-list encoding, then uses the generic finite list selector
and fixed-prefix erasure to recover every field.  No semantic parser or
record projection is treated as a zero-cost operation.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryVertexExcisionRecord

open Undec.Core.Holant.Complexity.Structured

abbrev recordEncoding : BitEncoding RecordWords :=
  TM2BinaryShapeRecord.RecordWords.bitEncoding

abbrev outerRowsEncoding :
    BitEncoding (List (List (List Bool))) :=
  listBitEncoding portRowEncoding

/-- Reinterpret the exact record bits as its nested row list. -/
noncomputable def recordRowsProgram :
    Program RecordWords (List (List (List Bool)))
      recordEncoding outerRowsEncoding where
  run := TM2BinaryShapeRecord.RecordWords.serialise
  outputSize :=
    Undec.Core.Holant.Complexity.PolynomialOutputSize.transport_encoding
      (rawFunction := id)
      TM2BinaryShapeRecord.RecordWords.serialise
      TM2BinaryShapeRecord.RecordWords.serialise
      (fun _ => rfl)
      (fun _ => rfl)
      (Program.identity outerRowsEncoding).outputSize
  polytime :=
    Undec.Core.Holant.Complexity.PolytimeComputable.transport_encoding
      (rawFunction := id)
      TM2BinaryShapeRecord.RecordWords.serialise
      TM2BinaryShapeRecord.RecordWords.serialise
      (fun _ => rfl)
      (fun _ => rfl)
      (Program.identity outerRowsEncoding).polytime

/-- Retrieve one fixed-index outer row, defaulting to empty. -/
noncomputable def fixedRowProgram (index : ℕ) :
    Program RecordWords (List (List Bool))
      recordEncoding portRowEncoding :=
  (selectFramedListGetD portRowEncoding []).comp
    ((constant recordEncoding natBitEncoding index).fanout
      recordRowsProgram)

/-- Retrieve the first word of a selected scalar row. -/
noncomputable def scalarWordProgram (index : ℕ) :
    Program RecordWords (List Bool)
      recordEncoding bitstringEncoding :=
  (selectFramedListGetD bitstringEncoding []).comp
    ((constant recordEncoding natBitEncoding 0).fanout
      (fixedRowProgram index))

theorem fixedRowProgram_run (record : RecordWords) (index : ℕ) :
    (fixedRowProgram index).run record =
      record.serialise[index]?.getD [] :=
  rfl

theorem scalarWordProgram_run (record : RecordWords) (index : ℕ) :
    (scalarWordProgram index).run record =
      (record.serialise[index]?.getD [])[0]?.getD [] :=
  rfl

/-- Physically erase the first outer row, retaining its tail. -/
noncomputable def eraseFirstOuterRowProgram :
    Program
      (List (List (List Bool)))
      (List (List (List Bool)))
      outerRowsEncoding outerRowsEncoding :=
  (projectSecond
    (optionBitEncoding portRowEncoding)
    outerRowsEncoding).comp
      ((selectEraseFramedList portRowEncoding).comp
        ((constant outerRowsEncoding natBitEncoding 0).fanout
          (Program.identity outerRowsEncoding)))

@[simp]
theorem eraseFirstOuterRowProgram_run
    (rows : List (List (List Bool))) :
    eraseFirstOuterRowProgram.run rows = rows.eraseIdx 0 :=
  rfl

/-- Eight fixed physical erasures leave precisely the port-row suffix of
any well-shaped record serialization. -/
noncomputable def eraseEightOuterRowsProgram :
    Program
      (List (List (List Bool)))
      (List (List (List Bool)))
      outerRowsEncoding outerRowsEncoding :=
  eraseFirstOuterRowProgram.comp
    (eraseFirstOuterRowProgram.comp
      (eraseFirstOuterRowProgram.comp
        (eraseFirstOuterRowProgram.comp
          (eraseFirstOuterRowProgram.comp
            (eraseFirstOuterRowProgram.comp
              (eraseFirstOuterRowProgram.comp
                eraseFirstOuterRowProgram))))))

/-- Extract the complete port table without inspecting payload words. -/
noncomputable def portRowsProgram :
    Program RecordWords (List (List (List Bool)))
      recordEncoding outerRowsEncoding :=
  (eraseEightOuterRowsProgram.comp recordRowsProgram).transport
    (fun record => record.portFlag)
    (fun record => by
      cases record
      rfl)

@[simp]
theorem portRowsProgram_run (record : RecordWords) :
    portRowsProgram.run record = record.portFlag :=
  rfl

/-- The first four fixed rows each contain their scalar field. -/
@[simp]
theorem scalarWordProgram_zero (record : RecordWords) :
    (scalarWordProgram 0).run record = record.flagCount := by
  simp [scalarWordProgram_run,
    TM2BinaryShapeRecord.RecordWords.serialise]

@[simp]
theorem scalarWordProgram_one (record : RecordWords) :
    (scalarWordProgram 1).run record = record.vertexCount := by
  simp [scalarWordProgram_run,
    TM2BinaryShapeRecord.RecordWords.serialise]

@[simp]
theorem scalarWordProgram_two (record : RecordWords) :
    (scalarWordProgram 2).run record = record.boundaryCount := by
  simp [scalarWordProgram_run,
    TM2BinaryShapeRecord.RecordWords.serialise]

@[simp]
theorem scalarWordProgram_three (record : RecordWords) :
    (scalarWordProgram 3).run record = record.circles := by
  simp [scalarWordProgram_run,
    TM2BinaryShapeRecord.RecordWords.serialise]

@[simp]
theorem fixedRowProgram_four (record : RecordWords) :
    (fixedRowProgram 4).run record = record.attach := by
  simp [fixedRowProgram_run,
    TM2BinaryShapeRecord.RecordWords.serialise]

@[simp]
theorem fixedRowProgram_five (record : RecordWords) :
    (fixedRowProgram 5).run record = record.pairing := by
  simp [fixedRowProgram_run,
    TM2BinaryShapeRecord.RecordWords.serialise]

@[simp]
theorem fixedRowProgram_six (record : RecordWords) :
    (fixedRowProgram 6).run record = record.arity := by
  simp [fixedRowProgram_run,
    TM2BinaryShapeRecord.RecordWords.serialise]

@[simp]
theorem fixedRowProgram_seven (record : RecordWords) :
    (fixedRowProgram 7).run record = record.boundaryFlag := by
  simp [fixedRowProgram_run,
    TM2BinaryShapeRecord.RecordWords.serialise]

end Undec.Core.Holant.Complexity.TM2BinaryVertexExcisionRecord
