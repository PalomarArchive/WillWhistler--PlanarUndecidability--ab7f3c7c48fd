module

public import Undec.Core.Holant.Complexity.TM2.BinaryVertexExcisionRecord.AttachmentEntry
public import Undec.Core.Holant.Complexity.Structured.IndexedRetainedWordRow

/-!
# Finite indexed attachment-row transformation

The retained context is parsed once, and the generic finite row host
generates one zero-based flag index per physical attachment frame.  It calls
the certified entry client, then emits the results in the original order.
The loop is bounded by the number of encoded frames, even for malformed
attachment words and out-of-range requested vertices.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryVertexExcisionRecord

open Undec.Core.Holant.Complexity.Structured

/-- Exact input encoding consumed by the indexed retained-row host. -/
abbrev attachmentRowInputEncoding :
    BitEncoding (AttachmentContext × List (List Bool)) :=
  TM2IndexedRetainedWordRow.inputEncoding
    attachmentContextEncoding bitstringEncoding

/-- Transform every attachment using its physical flag index. -/
def exciseAttachmentRow
    (input : AttachmentContext × List (List Bool)) :
    List (List Bool) :=
  input.2.mapIdx fun flag entry =>
    exciseAttachmentEntry (input.1, (flag, entry))

/-- Polynomial-time indexed row map obtained from the finite entry client. -/
noncomputable def exciseAttachmentRowProgram :
    Program
      (AttachmentContext × List (List Bool))
      (List (List Bool))
      attachmentRowInputEncoding portRowEncoding :=
  (indexedRetainedWordRow exciseAttachmentEntryProgram).transport
    exciseAttachmentRow
    (fun input => by
      rcases input with ⟨context, entries⟩
      exact indexedRetainedWordRow_run
        exciseAttachmentEntryProgram context entries)

@[simp]
theorem exciseAttachmentRowProgram_run
    (input : AttachmentContext × List (List Bool)) :
    exciseAttachmentRowProgram.run input =
      exciseAttachmentRow input :=
  rfl

/-- The complete mapped row is precisely the raw-word excision attachment
field, including the literal odd-word preservation branch. -/
theorem exciseAttachmentRow_record
    (record : RecordWords) (removedVertex : List Bool) :
    exciseAttachmentRow
        ((record.boundaryCount,
          (removedVertex, record.vertexPortRow removedVertex)),
          record.attach) =
      (RecordWords.exciseVertex
        (record, removedVertex)).attach := by
  rfl

/-- Exact finite TM2 polynomial-time endpoint for the whole attachment row. -/
theorem exciseAttachmentRow_polytime :
    PolytimeComputable
      attachmentRowInputEncoding portRowEncoding
      exciseAttachmentRow :=
  exciseAttachmentRowProgram.polytime

/-- Intermediate-size certificate for the mapped row. -/
theorem exciseAttachmentRow_polynomialOutputSize :
    PolynomialOutputSize
      attachmentRowInputEncoding portRowEncoding
      exciseAttachmentRow :=
  exciseAttachmentRowProgram.outputSize

end Undec.Core.Holant.Complexity.TM2BinaryVertexExcisionRecord
