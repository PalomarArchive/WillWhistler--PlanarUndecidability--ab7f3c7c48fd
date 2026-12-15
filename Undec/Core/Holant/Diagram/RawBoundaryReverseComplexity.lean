module

public import Undec.Core.Holant.Complexity.Structured.FramedList
public import Undec.Core.Holant.Complexity.Structured.Natural
public import Undec.Core.Holant.Complexity.Structured.AttachmentRow
public import Undec.Core.Holant.Complexity.TM2.BinaryBoundaryRecord.Endpoint
public import Undec.Core.Holant.Diagram.RawBoundaryReverse
public import Undec.Core.Holant.Diagram.RawShapeRecordComplexity

/-!
# Bit complexity components of raw boundary reversal

This operation-local module assembles the standard-machine runtime facts for
`RawShapeCode.reverseBoundary`.  The primitive sections expose reversal of
the unbounded `boundaryFlag` row, exact guarded reflection of one boundary
index, one complete parity-tagged attachment transformation, and the whole
shared-bound attachment row.  The final section transports the audited
fixed-record machine across the literally identical canonical-natural
encoding and establishes the complete raw-shape endpoint.

Semantic correctness, parser preservation, proof-level computability,
representation growth, and source topology remain in their independently
audited modules.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.RawShapeCode

/-- Proof-carrying standard-machine program for the exact guarded arithmetic
used by every boundary-labelled attachment. -/
def boundaryIndexReverseProgram :
    Complexity.Structured.Program
      (ℕ × ℕ) ℕ
      (prodBitEncoding natBitEncoding natBitEncoding)
      natBitEncoding :=
  Complexity.Structured.guardedReflect

@[simp]
theorem boundaryIndexReverseProgram_run
    (boundaryCount boundary : ℕ) :
    boundaryIndexReverseProgram.run
        (boundaryCount, boundary) =
      reverseBoundaryIndex boundaryCount boundary :=
  rfl

/-- The application program computes the literal malformed-input-safe
operation selected by raw boundary reversal. -/
theorem boundaryIndexReverseProgram_matches
    (code : RawShapeCode)
    (boundary : ℕ) :
    boundaryIndexReverseProgram.run
        (code.boundaryCount, boundary) =
      reverseBoundaryIndex code.boundaryCount boundary :=
  rfl

/-- Guarded boundary-index reflection reaches the standard polynomial-time
bit-machine endpoint under canonical binary naturals. -/
theorem boundaryIndexReverse_polytime :
    Complexity.PolytimeComputable
      (prodBitEncoding natBitEncoding natBitEncoding)
      natBitEncoding
      (fun values =>
        reverseBoundaryIndex values.1 values.2) := by
  change Complexity.PolytimeComputable
    (prodBitEncoding natBitEncoding natBitEncoding)
    natBitEncoding
    Complexity.TM2NaturalGuardedReflection.guardedReflect
  exact boundaryIndexReverseProgram.polytime

/-- Proof-carrying standard-machine program for one complete parity-tagged
boundary attachment. -/
def boundaryAttachmentReverseProgram :
    Complexity.Structured.Program
      (ℕ × ℕ) ℕ
      (prodBitEncoding natBitEncoding natBitEncoding)
      natBitEncoding :=
  Complexity.Structured.reflectAttachment

@[simp]
theorem boundaryAttachmentReverseProgram_run
    (boundaryCount entry : ℕ) :
    boundaryAttachmentReverseProgram.run
        (boundaryCount, entry) =
      reverseBoundaryAttachment boundaryCount entry :=
  rfl

/-- The application program computes the literal malformed-input-safe
attachment operation selected by raw boundary reversal. -/
theorem boundaryAttachmentReverseProgram_matches
    (code : RawShapeCode)
    (entry : ℕ) :
    boundaryAttachmentReverseProgram.run
        (code.boundaryCount, entry) =
      reverseBoundaryAttachment
        code.boundaryCount entry :=
  rfl

/-- Reflection of one parity-tagged attachment reaches the standard
polynomial-time bit-machine endpoint under canonical binary naturals. -/
theorem boundaryAttachmentReverse_polytime :
    Complexity.PolytimeComputable
      (prodBitEncoding natBitEncoding natBitEncoding)
      natBitEncoding
      (fun values =>
        reverseBoundaryAttachment
          values.1 values.2) := by
  change Complexity.PolytimeComputable
    (prodBitEncoding natBitEncoding natBitEncoding)
    natBitEncoding
    Complexity.TM2NaturalAttachmentReflection.reflectAttachment
  exact boundaryAttachmentReverseProgram.polytime

/-- Proof-carrying standard-machine program for the complete attachment row,
sharing one stored boundary count across all entries. -/
def attachmentRowReverseProgram :
    Complexity.Structured.Program
      (ℕ × List ℕ) (List ℕ)
      Complexity.TM2NaturalAttachmentRow.inputEncoding
      Complexity.TM2NaturalAttachmentRow.outputEncoding :=
  Complexity.Structured.reflectAttachmentRow

@[simp]
theorem attachmentRowReverseProgram_run
    (boundaryCount : ℕ)
    (entries : List ℕ) :
    attachmentRowReverseProgram.run
        (boundaryCount, entries) =
      entries.map
        (reverseBoundaryAttachment boundaryCount) :=
  rfl

/-- The completed shared-bound program computes literally the attachment
field selected by `RawShapeCode.reverseBoundary`. -/
theorem attachmentRowReverseProgram_matches
    (code : RawShapeCode) :
    attachmentRowReverseProgram.run
        (code.boundaryCount, code.attach) =
      code.reverseBoundary.attach := by
  rfl

/-- Complete shared-bound attachment-row reversal reaches the standard
polynomial-time bit-machine endpoint under canonical binary naturals and
canonical list framing. -/
theorem attachmentRowReverse_polytime :
    Complexity.PolytimeComputable
      Complexity.TM2NaturalAttachmentRow.inputEncoding
      Complexity.TM2NaturalAttachmentRow.outputEncoding
      (fun values =>
        values.2.map
          (reverseBoundaryAttachment values.1)) := by
  change Complexity.PolytimeComputable
    Complexity.TM2NaturalAttachmentRow.inputEncoding
    Complexity.TM2NaturalAttachmentRow.outputEncoding
    Complexity.TM2NaturalAttachmentRow.reflectAttachmentRow
  exact attachmentRowReverseProgram.polytime

/-- Proof-carrying standard-machine program for the exact list operation
used by the `boundaryFlag` field of raw boundary reversal. -/
def boundaryFlagReverseProgram :
    Complexity.Structured.Program
      (List ℕ) (List ℕ)
      (listBitEncoding natBitEncoding)
      (listBitEncoding natBitEncoding) :=
  Complexity.Structured.reverseFramedList
    natBitEncoding

@[simp]
theorem boundaryFlagReverseProgram_run
    (boundaryFlag : List ℕ) :
    boundaryFlagReverseProgram.run boundaryFlag =
      boundaryFlag.reverse :=
  rfl

/-- The operation-local program computes literally the field selected by
`RawShapeCode.reverseBoundary`, rather than a merely equivalent row. -/
theorem boundaryFlagReverseProgram_matches
    (code : RawShapeCode) :
    boundaryFlagReverseProgram.run code.boundaryFlag =
      code.reverseBoundary.boundaryFlag := by
  rfl

/-- The unbounded boundary-flag row transformation reaches the standard
polynomial-time bit-machine endpoint under its exact field encoding. -/
theorem boundaryFlagReverse_polytime :
    Complexity.PolytimeComputable
      (listBitEncoding natBitEncoding)
      (listBitEncoding natBitEncoding)
      List.reverse :=
  boundaryFlagReverseProgram.polytime

/-! ## Complete fixed-record endpoint -/

/-- Encode one natural row as the raw Boolean words consumed by the
fixed-record router. -/
abbrev encodeBoundaryRecordRow :
    List ℕ → List (List Bool) :=
  encodeRecordRow

/-- Representation-identical Boolean-word view of a raw shape record. -/
abbrev boundaryRecordWords :
    RawShapeCode →
      Complexity.TM2BinaryBoundaryRecord.RecordWords :=
  recordWords

/-- The word-record serialisation is exactly the pointwise encoded natural
serialisation. -/
theorem boundaryRecordWords_serialise
    (code : RawShapeCode) :
    (boundaryRecordWords code).serialise =
      code.serialise.map encodeBoundaryRecordRow := by
  exact recordWords_serialise code

/-- Reinterpreting canonical naturals as their Boolean words changes no
physical input bit. -/
theorem boundaryRecordWords_input_encode
    (code : RawShapeCode) :
    Complexity.TM2BinaryBoundaryRecord.RecordWords.bitEncoding.encode
        (boundaryRecordWords code) =
      bitEncoding.encode code := by
  exact recordWords_encode code

/-- The raw attachment-row word map agrees with the pointwise encoding used
by `RawShapeCode.reverseBoundary`. -/
theorem boundaryRecordWords_attachment
    (boundaryCount : ℕ)
    (attach : List ℕ) :
    Complexity.TM2BinaryAttachmentRowMap.reflectAttachmentRowWords
        (natBitEncoding.encode boundaryCount,
          attach.map natBitEncoding.encode) =
      (attach.map
        (reverseBoundaryAttachment boundaryCount)).map
          natBitEncoding.encode := by
  have reflected :=
    Complexity.TM2NaturalAttachmentRow.reflectAttachmentRowWords_encodeNat
      (boundaryCount, attach)
  simp only [
    Complexity.TM2NaturalAttachmentRow.encodeNaturalRow] at reflected
  rw [reflected]
  simp only [
    Complexity.TM2NaturalAttachmentRow.reflectAttachmentRow,
    List.map_map]
  apply List.map_congr_left
  intro entry _
  congr 1

/-- The Boolean-word operation is exactly the pointwise encoding of raw
natural boundary reversal. -/
theorem boundaryRecordWords_reverseBoundary
    (code : RawShapeCode) :
    (boundaryRecordWords code).reverseBoundary =
      boundaryRecordWords code.reverseBoundary := by
  rcases code with
    ⟨flagCount, vertexCount, boundaryCount,
      attach, pairing, arity, portFlag,
      boundaryFlag, circles⟩
  simp [boundaryRecordWords, recordWords,
    encodeRecordRow,
    Complexity.TM2BinaryBoundaryRecord.RecordWords.reverseBoundary,
    reverseBoundary]
  exact
    (by
      simpa [List.map_map] using
        boundaryRecordWords_attachment
          boundaryCount attach)

/-- The output of the Boolean-word machine is literally the public encoding
of the natural raw-shape result. -/
theorem boundaryRecordWords_output_encode
    (code : RawShapeCode) :
    Complexity.TM2BinaryBoundaryRecord.RecordWords.bitEncoding.encode
        ((boundaryRecordWords code).reverseBoundary) =
      bitEncoding.encode code.reverseBoundary := by
  rw [boundaryRecordWords_reverseBoundary,
    boundaryRecordWords_input_encode]

/-- Concrete standard-machine witness for complete raw-shape boundary
reversal.  It is the same finite machine and time polynomial as the
word-record endpoint. -/
noncomputable def reverseBoundaryPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      bitEncoding.encode bitEncoding.encode
      reverseBoundary :=
  Complexity.transportPolytimeWitness
    boundaryRecordWords reverseBoundary
    boundaryRecordWords_input_encode
    boundaryRecordWords_output_encode
    Complexity.TM2BinaryBoundaryRecord.reverseBoundaryPolytimeWitness

/-- Complete raw boundary reversal is polynomial-time in its exact external
bit encoding, including on malformed raw records. -/
theorem reverseBoundary_polytime :
    Complexity.PolytimeComputable
      bitEncoding bitEncoding reverseBoundary :=
  ⟨reverseBoundaryPolytimeWitness⟩

end Undec.Core.Holant.Diagram.RawShapeCode
