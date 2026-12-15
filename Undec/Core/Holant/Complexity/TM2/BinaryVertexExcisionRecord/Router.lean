module

public import Undec.Core.Holant.Complexity.TM2.BinaryVertexExcisionRecord.Assembly

/-!
# Composed finite router for arbitrary-word vertex excision

All record projections in this file are finite framed-list scans from the
actual public encoding.  Each changed field is computed by a separately
certified finite TM2 program; unchanged fields are copied by the same
encoded projections.  The fixed-prefix assembler rebuilds the exact
nine-field raw record word.  The final endpoint transports that assembled
word across literal equality with the record encoding.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryVertexExcisionRecord

open Undec.Core.Holant.Complexity.Structured

/-! ## Public input projections and field extraction -/

private noncomputable def inputRecordProgram :
    Program InputWords RecordWords inputEncoding recordEncoding :=
  projectFirst recordEncoding bitstringEncoding

private noncomputable def inputIndexProgram :
    Program InputWords (List Bool) inputEncoding bitstringEncoding :=
  projectSecond recordEncoding bitstringEncoding

private noncomputable def sourceScalarProgram (position : ℕ) :
    Program InputWords (List Bool)
      inputEncoding bitstringEncoding :=
  (scalarWordProgram position).comp inputRecordProgram

private noncomputable def sourceRowProgram (position : ℕ) :
    Program InputWords (List (List Bool))
      inputEncoding portRowEncoding :=
  (fixedRowProgram position).comp inputRecordProgram

private noncomputable def portSelectProgram :
    Program InputWords
      (List (List Bool) × List (List (List Bool)))
      inputEncoding
      (prodBitEncoding portRowEncoding portTableEncoding) :=
  selectErasePortTableWordsProgram.comp
    (inputIndexProgram.fanout
      (portRowsProgram.comp inputRecordProgram))

private noncomputable def selectedRowProgram :
    Program InputWords (List (List Bool))
      inputEncoding portRowEncoding :=
  (projectFirst portRowEncoding portTableEncoding).comp
    portSelectProgram

private noncomputable def survivingPortRowsProgram :
    Program InputWords (List (List (List Bool)))
      inputEncoding portTableEncoding :=
  (projectSecond portRowEncoding portTableEncoding).comp
    portSelectProgram

/-! ## Changed field programs -/

private noncomputable def countUpdateProgram :
    Program InputWords (List Bool × List Bool)
      inputEncoding
      (prodBitEncoding bitstringEncoding bitstringEncoding) :=
  changedCountWordsProgram.comp
    ((sourceScalarProgram 1).fanout
      ((sourceScalarProgram 2).fanout
        selectedRowProgram))

private noncomputable def updatedVertexCountProgram :
    Program InputWords (List Bool)
      inputEncoding bitstringEncoding :=
  (projectFirst bitstringEncoding bitstringEncoding).comp
    countUpdateProgram

private noncomputable def updatedBoundaryCountProgram :
    Program InputWords (List Bool)
      inputEncoding bitstringEncoding :=
  (projectSecond bitstringEncoding bitstringEncoding).comp
    countUpdateProgram

private noncomputable def updatedAttachmentProgram :
    Program InputWords (List (List Bool))
      inputEncoding portRowEncoding :=
  exciseAttachmentRowProgram.comp
    (((sourceScalarProgram 2).fanout
      (inputIndexProgram.fanout selectedRowProgram)).fanout
        (sourceRowProgram 4))

private noncomputable def updatedArityProgram :
    Program InputWords (List (List Bool))
      inputEncoding portRowEncoding :=
  eraseArityWordsProgram.comp
    (inputIndexProgram.fanout (sourceRowProgram 6))

private noncomputable def updatedBoundaryRowProgram :
    Program InputWords (List (List Bool))
      inputEncoding portRowEncoding :=
  appendBoundaryWordsProgram.comp
    ((sourceRowProgram 7).fanout selectedRowProgram)

@[simp]
private theorem sourceScalarProgram_run
    (record : RecordWords) (removedVertex : List Bool)
    (position : ℕ) :
    (sourceScalarProgram position).run (record, removedVertex) =
      (scalarWordProgram position).run record :=
  rfl

@[simp]
private theorem sourceRowProgram_run
    (record : RecordWords) (removedVertex : List Bool)
    (position : ℕ) :
    (sourceRowProgram position).run (record, removedVertex) =
      (fixedRowProgram position).run record :=
  rfl

@[simp]
private theorem inputIndexProgram_run
    (record : RecordWords) (removedVertex : List Bool) :
    inputIndexProgram.run (record, removedVertex) =
      removedVertex :=
  rfl

@[simp]
private theorem portSelectProgram_run
    (record : RecordWords) (removedVertex : List Bool) :
    portSelectProgram.run (record, removedVertex) =
      (record.vertexPortRow removedVertex,
        Undec.Core.Holant.Encoding.IndexRemoval.eraseOne
          record.portFlag (littleEndianValue removedVertex)) := by
  simp [portSelectProgram, inputRecordProgram,
    selectErasePortTableWords_record]

@[simp]
private theorem selectedRowProgram_run
    (record : RecordWords) (removedVertex : List Bool) :
    selectedRowProgram.run (record, removedVertex) =
      record.vertexPortRow removedVertex := by
  simp [selectedRowProgram]

@[simp]
private theorem survivingPortRowsProgram_run
    (record : RecordWords) (removedVertex : List Bool) :
    survivingPortRowsProgram.run (record, removedVertex) =
      (RecordWords.exciseVertex
        (record, removedVertex)).portFlag := by
  simp [survivingPortRowsProgram]

@[simp]
private theorem countUpdateProgram_run
    (record : RecordWords) (removedVertex : List Bool) :
    countUpdateProgram.run (record, removedVertex) =
      ((RecordWords.exciseVertex
          (record, removedVertex)).vertexCount,
        (RecordWords.exciseVertex
          (record, removedVertex)).boundaryCount) := by
  simp [countUpdateProgram, changedCountWords_record]

@[simp]
private theorem updatedVertexCountProgram_run
    (record : RecordWords) (removedVertex : List Bool) :
    updatedVertexCountProgram.run (record, removedVertex) =
      (RecordWords.exciseVertex
        (record, removedVertex)).vertexCount := by
  simp [updatedVertexCountProgram]

@[simp]
private theorem updatedBoundaryCountProgram_run
    (record : RecordWords) (removedVertex : List Bool) :
    updatedBoundaryCountProgram.run (record, removedVertex) =
      (RecordWords.exciseVertex
        (record, removedVertex)).boundaryCount := by
  simp [updatedBoundaryCountProgram]

@[simp]
private theorem updatedAttachmentProgram_run
    (record : RecordWords) (removedVertex : List Bool) :
    updatedAttachmentProgram.run (record, removedVertex) =
      (RecordWords.exciseVertex
        (record, removedVertex)).attach := by
  simp [updatedAttachmentProgram, exciseAttachmentRow_record]

@[simp]
private theorem updatedArityProgram_run
    (record : RecordWords) (removedVertex : List Bool) :
    updatedArityProgram.run (record, removedVertex) =
      (RecordWords.exciseVertex
        (record, removedVertex)).arity := by
  simp [updatedArityProgram, eraseArityWords_record]

@[simp]
private theorem updatedBoundaryRowProgram_run
    (record : RecordWords) (removedVertex : List Bool) :
    updatedBoundaryRowProgram.run (record, removedVertex) =
      (RecordWords.exciseVertex
        (record, removedVertex)).boundaryFlag := by
  simp [updatedBoundaryRowProgram, appendBoundaryWords_record]

/-! ## Fixed output rows and complete prefix -/

private noncomputable def scalarRowProgram
    (wordProgram : Program InputWords (List Bool)
      inputEncoding bitstringEncoding) :
    Program InputWords (List (List Bool))
      inputEncoding portRowEncoding :=
  (singletonFramedList bitstringEncoding).comp wordProgram

private noncomputable def outputFields0 :
    Program InputWords (RowPrefix 0)
      inputEncoding (rowPrefixEncoding 0) :=
  survivingPortRowsProgram

private noncomputable def outputFields1 :
    Program InputWords (RowPrefix 1)
      inputEncoding (rowPrefixEncoding 1) :=
  updatedBoundaryRowProgram.fanout outputFields0

private noncomputable def outputFields2 :
    Program InputWords (RowPrefix 2)
      inputEncoding (rowPrefixEncoding 2) :=
  updatedArityProgram.fanout outputFields1

private noncomputable def outputFields3 :
    Program InputWords (RowPrefix 3)
      inputEncoding (rowPrefixEncoding 3) :=
  (sourceRowProgram 5).fanout outputFields2

private noncomputable def outputFields4 :
    Program InputWords (RowPrefix 4)
      inputEncoding (rowPrefixEncoding 4) :=
  updatedAttachmentProgram.fanout outputFields3

private noncomputable def outputFields5 :
    Program InputWords (RowPrefix 5)
      inputEncoding (rowPrefixEncoding 5) :=
  (scalarRowProgram (sourceScalarProgram 3)).fanout
    outputFields4

private noncomputable def outputFields6 :
    Program InputWords (RowPrefix 6)
      inputEncoding (rowPrefixEncoding 6) :=
  (scalarRowProgram updatedBoundaryCountProgram).fanout
    outputFields5

private noncomputable def outputFields7 :
    Program InputWords (RowPrefix 7)
      inputEncoding (rowPrefixEncoding 7) :=
  (scalarRowProgram updatedVertexCountProgram).fanout
    outputFields6

private noncomputable def outputFields8 :
    Program InputWords (RowPrefix 8)
      inputEncoding (rowPrefixEncoding 8) :=
  (scalarRowProgram (sourceScalarProgram 0)).fanout
    outputFields7

@[simp]
private theorem scalarRowProgram_run
    (wordProgram : Program InputWords (List Bool)
      inputEncoding bitstringEncoding)
    (input : InputWords) :
    (scalarRowProgram wordProgram).run input =
      [wordProgram.run input] :=
  rfl

@[simp]
private theorem outputFields0_run (input : InputWords) :
    outputFields0.run input =
      survivingPortRowsProgram.run input :=
  rfl

@[simp]
private theorem outputFields1_run (input : InputWords) :
    outputFields1.run input =
      (updatedBoundaryRowProgram.run input,
        outputFields0.run input) :=
  rfl

@[simp]
private theorem outputFields2_run (input : InputWords) :
    outputFields2.run input =
      (updatedArityProgram.run input,
        outputFields1.run input) :=
  rfl

@[simp]
private theorem outputFields3_run (input : InputWords) :
    outputFields3.run input =
      ((sourceRowProgram 5).run input,
        outputFields2.run input) :=
  rfl

@[simp]
private theorem outputFields4_run (input : InputWords) :
    outputFields4.run input =
      (updatedAttachmentProgram.run input,
        outputFields3.run input) :=
  rfl

@[simp]
private theorem outputFields5_run (input : InputWords) :
    outputFields5.run input =
      ((scalarRowProgram (sourceScalarProgram 3)).run input,
        outputFields4.run input) :=
  rfl

@[simp]
private theorem outputFields6_run (input : InputWords) :
    outputFields6.run input =
      ((scalarRowProgram updatedBoundaryCountProgram).run input,
        outputFields5.run input) :=
  rfl

@[simp]
private theorem outputFields7_run (input : InputWords) :
    outputFields7.run input =
      ((scalarRowProgram updatedVertexCountProgram).run input,
        outputFields6.run input) :=
  rfl

@[simp]
private theorem outputFields8_run (input : InputWords) :
    outputFields8.run input =
      ((scalarRowProgram (sourceScalarProgram 0)).run input,
        outputFields7.run input) :=
  rfl

/-- Concrete finite program for all serialized output rows. -/
@[no_expose] noncomputable def outputRowsProgram :
    Program InputWords (List (List (List Bool)))
      inputEncoding outerRowsEncoding :=
  (assembleRowsProgram 8).comp outputFields8

/-- The assembled row list is definitionally the serialization of the
complete arbitrary-word excision result, field by field. -/
theorem outputRowsProgram_run (input : InputWords) :
    outputRowsProgram.run input =
      (RecordWords.exciseVertex input).serialise := by
  rcases input with ⟨record, removedVertex⟩
  simp only [outputRowsProgram, Program.comp_run,
    assembleRowsProgram_run]
  simp only [outputFields8_run, outputFields7_run,
    outputFields6_run, outputFields5_run,
    outputFields4_run, outputFields3_run,
    outputFields2_run, outputFields1_run,
    outputFields0_run, scalarRowProgram_run,
    sourceScalarProgram_run,
    sourceRowProgram_run, scalarWordProgram_zero,
    scalarWordProgram_three, fixedRowProgram_five,
    updatedVertexCountProgram_run,
    updatedBoundaryCountProgram_run,
    updatedAttachmentProgram_run, updatedArityProgram_run,
    updatedBoundaryRowProgram_run,
    survivingPortRowsProgram_run, prefixRows,
    TM2BinaryShapeRecord.RecordWords.serialise,
    RecordWords.exciseVertex_flagCount,
    RecordWords.exciseVertex_circles]
  rfl

/-- Assembled nested-list bytes coincide exactly with the public output
record encoding. -/
theorem outputRowsProgram_encode (input : InputWords) :
    outerRowsEncoding.encode (outputRowsProgram.run input) =
      recordEncoding.encode (RecordWords.exciseVertex input) := by
  rw [outputRowsProgram_run]
  rfl

/-- Complete arbitrary-word vertex excision has a finite standard TM2
polynomial-time implementation on the exact public encodings. -/
theorem exciseVertex_polytime :
    PolytimeComputable
      inputEncoding recordEncoding
      RecordWords.exciseVertex := by
  exact Undec.Core.Holant.Complexity.PolytimeComputable.transport_encoding
    (rawFunction := outputRowsProgram.run)
    (fun input : InputWords => input)
    RecordWords.exciseVertex
    (fun _ => rfl)
    outputRowsProgram_encode
    outputRowsProgram.polytime

/-- Full proof-carrying router, including the independent cubic output
bound used for subsequent machine composition. -/
noncomputable def exciseVertexProgram :
    Program InputWords RecordWords
      inputEncoding recordEncoding where
  run := RecordWords.exciseVertex
  outputSize := RecordWords.exciseVertex_polynomialOutputSize
  polytime := exciseVertex_polytime

end Undec.Core.Holant.Complexity.TM2BinaryVertexExcisionRecord
