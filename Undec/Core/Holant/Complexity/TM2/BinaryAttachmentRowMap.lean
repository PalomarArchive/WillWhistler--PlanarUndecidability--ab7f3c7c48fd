module

public import Undec.Core.Holant.Complexity.TM2.BinaryAttachmentRow

/-!
# Order-preserving raw attachment-row map

The custom shared-bound host emits its mapped frames in reverse order.
This module restores the intended order by composing that host with the
generic framed-list reversal machine.  It contains no new transition
system: its only machine theorem is the standard size-aware composition
of two independently audited endpoints.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryAttachmentRowMap

/-- Intended order-preserving raw row transformation. -/
def reflectAttachmentRowWords
    (words : List Bool × List (List Bool)) :
    List (List Bool) :=
  words.2.map fun entry =>
    TM2BinaryAttachmentRow.reflectedEntry
      words.1 entry

/-- Order-preserving raw row transformation has polynomial output size. -/
theorem reflectAttachmentRowWords_polynomialOutputSize :
    PolynomialOutputSize
      TM2BinaryAttachmentRow.inputEncoding
      TM2BinaryAttachmentRow.outputEncoding
      reflectAttachmentRowWords := by
  change
    PolynomialOutputSize
      TM2BinaryAttachmentRow.inputEncoding
      (listBitEncoding bitstringEncoding)
      (fun words =>
        words.2.map fun entry =>
          TM2BinaryAttachmentRow.reflectedEntry
            words.1 entry)
  have composite :=
    (TM2FramedList.reverse_polynomialOutputSize
      bitstringEncoding).comp
        TM2BinaryAttachmentRow.reverseMappedRowWords_polynomialOutputSize
  simpa [TM2BinaryAttachmentRow.outputEncoding,
    Function.comp_def,
    reflectAttachmentRowWords,
    TM2BinaryAttachmentRow.reverseMappedRowWords] using
      composite

/-- Explicit composed-machine witness for the order-preserving raw row
transformation. Naming this witness exposes its finite machine to callers
which embed the completed row map as one branch of a larger host. -/
noncomputable def reflectAttachmentRowWordsPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      TM2BinaryAttachmentRow.inputEncoding.encode
      TM2BinaryAttachmentRow.outputEncoding.encode
      reflectAttachmentRowWords := by
  let composed :=
    TM2Composition.composeWitness
      TM2BinaryAttachmentRow.inputEncoding.encode
      TM2BinaryAttachmentRow.outputEncoding.encode
      TM2BinaryAttachmentRow.outputEncoding.encode
      TM2BinaryAttachmentRow.reverseMappedRowWords
      List.reverse
      TM2BinaryAttachmentRow.reverseMappedRowWordsPolytimeWitness
      (TM2FramedList.reversePolytimeWitness
        bitstringEncoding)
      (monomialMajorant 2 2)
      (fun words => by
        rcases words with ⟨boundary, entries⟩
        simpa only [BitEncoding.size, monomialMajorant_eval] using
          TM2BinaryAttachmentRow.reverseMappedRowWords_size_le
            boundary entries)
  change
    Turing.TM2ComputableInPolyTime
      TM2BinaryAttachmentRow.inputEncoding.encode
      TM2BinaryAttachmentRow.outputEncoding.encode
      (fun words =>
        words.2.map fun entry =>
          TM2BinaryAttachmentRow.reflectedEntry
            words.1 entry)
  simpa [Function.comp_def,
    TM2BinaryAttachmentRow.reverseMappedRowWords] using
      composed

/-- Order-preserving raw row transformation is polynomial-time on the
standard composed TM2. -/
theorem reflectAttachmentRowWords_polytime :
    PolytimeComputable
      TM2BinaryAttachmentRow.inputEncoding
      TM2BinaryAttachmentRow.outputEncoding
      reflectAttachmentRowWords := by
  change
    PolytimeComputable
      TM2BinaryAttachmentRow.inputEncoding
      (listBitEncoding bitstringEncoding)
      (fun words =>
        words.2.map fun entry =>
          TM2BinaryAttachmentRow.reflectedEntry
            words.1 entry)
  exact ⟨reflectAttachmentRowWordsPolytimeWitness⟩

end Undec.Core.Holant.Complexity.TM2BinaryAttachmentRowMap
