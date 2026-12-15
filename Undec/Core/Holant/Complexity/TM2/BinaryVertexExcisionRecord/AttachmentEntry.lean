module

public import Undec.Core.Holant.Complexity.TM2.BinaryVertexExcisionRecord.Boundary
public import Undec.Core.Holant.Complexity.Structured.Conditional
public import Undec.Core.Holant.Complexity.Structured.Finite
public import Undec.Core.Holant.Complexity.Structured.FramedListFirstIndex
public import Undec.Core.Holant.Complexity.Structured.Natural
public import Undec.Core.Holant.Complexity.TM2.NatShift

/-!
# One indexed attachment transformation during vertex excision

The retained context contains the old boundary-count word, removed-vertex
word, and selected port row.  A finite client computes the transformed
attachment for one physical flag index and one arbitrary attachment word.
This client is designed for the existing indexed retained-row host.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryVertexExcisionRecord

open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Encoding.IndexRemoval

/-- Retained context parsed once by the indexed attachment-row host. -/
abbrev AttachmentContext :=
  List Bool × (List Bool × List (List Bool))

abbrev attachmentContextEncoding : BitEncoding AttachmentContext :=
  prodBitEncoding bitstringEncoding
    (prodBitEncoding bitstringEncoding portRowEncoding)

abbrev AttachmentEntryInput :=
  AttachmentContext × (ℕ × List Bool)

abbrev attachmentEntryEncoding : BitEncoding AttachmentEntryInput :=
  prodBitEncoding attachmentContextEncoding
    (prodBitEncoding natBitEncoding bitstringEncoding)

/-! The following projections are genuine encoded-product machines. -/

private noncomputable def contextProgram :
    Program AttachmentEntryInput AttachmentContext
      attachmentEntryEncoding attachmentContextEncoding :=
  projectFirst attachmentContextEncoding
    (prodBitEncoding natBitEncoding bitstringEncoding)

private noncomputable def indexedEntryProgram :
    Program AttachmentEntryInput (ℕ × List Bool)
      attachmentEntryEncoding
      (prodBitEncoding natBitEncoding bitstringEncoding) :=
  projectSecond attachmentContextEncoding
    (prodBitEncoding natBitEncoding bitstringEncoding)

private noncomputable def boundaryWordProgram :
    Program AttachmentEntryInput (List Bool)
      attachmentEntryEncoding bitstringEncoding :=
  (projectFirst bitstringEncoding
    (prodBitEncoding bitstringEncoding portRowEncoding)).comp
      contextProgram

private noncomputable def removedWordProgram :
    Program AttachmentEntryInput (List Bool)
      attachmentEntryEncoding bitstringEncoding :=
  ((projectFirst bitstringEncoding portRowEncoding).comp
    (projectSecond bitstringEncoding
      (prodBitEncoding bitstringEncoding portRowEncoding))).comp
        contextProgram

private noncomputable def selectedRowProgram :
    Program AttachmentEntryInput (List (List Bool))
      attachmentEntryEncoding portRowEncoding :=
  ((projectSecond bitstringEncoding portRowEncoding).comp
    (projectSecond bitstringEncoding
      (prodBitEncoding bitstringEncoding portRowEncoding))).comp
        contextProgram

private noncomputable def flagProgram :
    Program AttachmentEntryInput ℕ
      attachmentEntryEncoding natBitEncoding :=
  (projectFirst natBitEncoding bitstringEncoding).comp
    indexedEntryProgram

private noncomputable def entryWordProgram :
    Program AttachmentEntryInput (List Bool)
      attachmentEntryEncoding bitstringEncoding :=
  (projectSecond natBitEncoding bitstringEncoding).comp
    indexedEntryProgram

private noncomputable def removedValueProgram :
    Program AttachmentEntryInput ℕ
      attachmentEntryEncoding natBitEncoding :=
  TM2CanonicalNatural.valueProgram.comp removedWordProgram

private noncomputable def entryValueProgram :
    Program AttachmentEntryInput ℕ
      attachmentEntryEncoding natBitEncoding :=
  TM2CanonicalNatural.valueProgram.comp entryWordProgram

private noncomputable def entryHalfProgram :
    Program AttachmentEntryInput ℕ
      attachmentEntryEncoding natBitEncoding :=
  divTwo.comp entryValueProgram

private noncomputable def firstPortIndexProgram :
    Program AttachmentEntryInput ℕ
      attachmentEntryEncoding natBitEncoding :=
  (firstIndexFramedList bitstringEncoding).comp
    ((TM2CanonicalNatural.wordProgram.comp flagProgram).fanout
      selectedRowProgram)

private noncomputable def redirectedValueProgram :
    Program AttachmentEntryInput ℕ
      attachmentEntryEncoding natBitEncoding :=
  TM2NatShift.doubleAddOneProgram.comp
    (add.comp
      ((TM2CanonicalNatural.valueProgram.comp boundaryWordProgram).fanout
        firstPortIndexProgram))

private noncomputable def survivingValueProgram :
    Program AttachmentEntryInput ℕ
      attachmentEntryEncoding natBitEncoding :=
  TM2NatShift.doubleProgram.comp
    (compressOne.comp
      (removedValueProgram.fanout entryHalfProgram))

private noncomputable def sameVertexProgram :
    Program AttachmentEntryInput Bool
      attachmentEntryEncoding boolBitEncoding :=
  equal.comp (entryHalfProgram.fanout removedValueProgram)

private noncomputable def evenEntryProgram :
    Program AttachmentEntryInput Bool
      attachmentEntryEncoding boolBitEncoding :=
  (ofFiniteDomain boolBitEncoding boolBitEncoding Bool.not).comp
    (parity.comp entryValueProgram)

private noncomputable def redirectedWordProgram :
    Program AttachmentEntryInput (List Bool)
      attachmentEntryEncoding bitstringEncoding :=
  TM2CanonicalNatural.wordProgram.comp redirectedValueProgram

private noncomputable def survivingWordProgram :
    Program AttachmentEntryInput (List Bool)
      attachmentEntryEncoding bitstringEncoding :=
  TM2CanonicalNatural.wordProgram.comp survivingValueProgram

private noncomputable def evenBranchProgram :
    Program AttachmentEntryInput (List Bool)
      attachmentEntryEncoding bitstringEncoding :=
  (selectByBool bitstringEncoding).comp
    (sameVertexProgram.fanout
      (redirectedWordProgram.fanout survivingWordProgram))

/-- The composed standard TM2 program for one attachment entry. -/
@[no_expose] protected noncomputable def attachmentCandidateProgram :
    Program AttachmentEntryInput (List Bool)
      attachmentEntryEncoding bitstringEncoding :=
  (selectByBool bitstringEncoding).comp
    (evenEntryProgram.fanout
      (evenBranchProgram.fanout entryWordProgram))

open Undec.Core.Holant.Complexity.TM2BinaryVertexExcisionRecord (attachmentCandidateProgram)

@[simp]
private theorem boundaryWordProgram_run (input : AttachmentEntryInput) :
    boundaryWordProgram.run input = input.1.1 :=
  rfl

@[simp]
private theorem removedWordProgram_run (input : AttachmentEntryInput) :
    removedWordProgram.run input = input.1.2.1 :=
  rfl

@[simp]
private theorem selectedRowProgram_run (input : AttachmentEntryInput) :
    selectedRowProgram.run input = input.1.2.2 :=
  rfl

@[simp]
private theorem flagProgram_run (input : AttachmentEntryInput) :
    flagProgram.run input = input.2.1 :=
  rfl

@[simp]
private theorem entryWordProgram_run (input : AttachmentEntryInput) :
    entryWordProgram.run input = input.2.2 :=
  rfl

@[simp]
private theorem removedValueProgram_run (input : AttachmentEntryInput) :
    removedValueProgram.run input =
      littleEndianValue input.1.2.1 := by
  simp [removedValueProgram, TM2CanonicalNatural.valueProgram]

@[simp]
private theorem entryValueProgram_run (input : AttachmentEntryInput) :
    entryValueProgram.run input =
      littleEndianValue input.2.2 := by
  simp [entryValueProgram, TM2CanonicalNatural.valueProgram]

@[simp]
private theorem entryHalfProgram_run (input : AttachmentEntryInput) :
    entryHalfProgram.run input =
      littleEndianValue input.2.2 / 2 := by
  simp [entryHalfProgram]

@[simp]
private theorem firstPortIndexProgram_run (input : AttachmentEntryInput) :
    firstPortIndexProgram.run input =
      input.1.2.2.idxOf (natBitEncoding.encode input.2.1) := by
  simp [firstPortIndexProgram, TM2CanonicalNatural.wordProgram]

@[simp]
private theorem redirectedValueProgram_run (input : AttachmentEntryInput) :
    redirectedValueProgram.run input =
      2 * (littleEndianValue input.1.1 +
        input.1.2.2.idxOf (natBitEncoding.encode input.2.1)) + 1 := by
  simp [redirectedValueProgram, TM2CanonicalNatural.valueProgram,
    TM2NatShift.doubleAddOneProgram]

@[simp]
private theorem survivingValueProgram_run (input : AttachmentEntryInput) :
    survivingValueProgram.run input =
      2 * compressOne (littleEndianValue input.1.2.1)
        (littleEndianValue input.2.2 / 2) := by
  simp [survivingValueProgram, TM2NatShift.doubleProgram]

@[simp]
private theorem sameVertexProgram_run (input : AttachmentEntryInput) :
    sameVertexProgram.run input =
      decide (littleEndianValue input.2.2 / 2 =
        littleEndianValue input.1.2.1) := by
  simp [sameVertexProgram]

@[simp]
private theorem evenEntryProgram_run (input : AttachmentEntryInput) :
    evenEntryProgram.run input =
      decide (littleEndianValue input.2.2 % 2 = 0) := by
  let value := littleEndianValue input.2.2
  have hmod : value % 2 < 2 := Nat.mod_lt value (by decide)
  by_cases hzero : value % 2 = 0
  · simp [evenEntryProgram, value, hzero]
  · have hone : value % 2 = 1 := by omega
    simp [evenEntryProgram, value, hone]

/-- The total Boolean-word transformation computed by the finite entry
client, independent of a complete record's unrelated fields. -/
def exciseAttachmentEntry
    (input : AttachmentEntryInput) : List Bool :=
  let boundaryCount := input.1.1
  let removedVertex := input.1.2.1
  let selectedRow := input.1.2.2
  let flag := input.2.1
  let entry := input.2.2
  if littleEndianValue entry % 2 = 0 then
    if littleEndianValue entry / 2 = littleEndianValue removedVertex then
      natBitEncoding.encode
        (2 * (littleEndianValue boundaryCount +
          selectedRow.idxOf (natBitEncoding.encode flag)) + 1)
    else
      natBitEncoding.encode
        (2 * compressOne (littleEndianValue removedVertex)
          (littleEndianValue entry / 2))
  else
    entry

/-- Exact semantics of the composed finite entry machine. -/
theorem attachmentCandidateProgram_run (input : AttachmentEntryInput) :
    attachmentCandidateProgram.run input =
      exciseAttachmentEntry input := by
  simp [attachmentCandidateProgram, evenBranchProgram,
    redirectedWordProgram, survivingWordProgram,
    TM2CanonicalNatural.wordProgram,
    exciseAttachmentEntry]

/-- The actual entry client exposes the raw-word specification as its run
function while retaining the composed finite-machine certificates. -/
noncomputable def exciseAttachmentEntryProgram :
    Program AttachmentEntryInput (List Bool)
      attachmentEntryEncoding bitstringEncoding :=
  attachmentCandidateProgram.transport
    exciseAttachmentEntry attachmentCandidateProgram_run

/-- Its result is exactly the attachment transformation specified for a
complete raw record. -/
theorem exciseAttachmentEntry_record
    (record : RecordWords) (removedVertex : List Bool)
    (flag : ℕ) (entry : List Bool) :
    exciseAttachmentEntry
        ((record.boundaryCount,
          (removedVertex, record.vertexPortRow removedVertex)),
          (flag, entry)) =
      record.exciseAttachment removedVertex flag entry :=
  rfl

theorem exciseAttachmentEntry_polytime :
    PolytimeComputable
      attachmentEntryEncoding bitstringEncoding
      exciseAttachmentEntry :=
  exciseAttachmentEntryProgram.polytime

theorem exciseAttachmentEntry_polynomialOutputSize :
    PolynomialOutputSize
      attachmentEntryEncoding bitstringEncoding
      exciseAttachmentEntry :=
  exciseAttachmentEntryProgram.outputSize

end Undec.Core.Holant.Complexity.TM2BinaryVertexExcisionRecord
