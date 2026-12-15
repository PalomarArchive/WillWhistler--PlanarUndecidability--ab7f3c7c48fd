module

public import Undec.Core.Holant.Complexity.Structured.Definition
public import Undec.Core.Holant.Complexity.TM2.BinaryAttachmentShift
public import Undec.Core.Holant.Complexity.TM2.BinaryAttachmentShiftRow
public import Undec.Core.Holant.Complexity.TM2.NaturalAttachmentShift
public import Undec.Core.Holant.Complexity.TM2.NaturalAttachmentShiftRow

/-!
# Structured parity-selected attachment shifting

Proof-carrying registration of the one-entry and pointwise-row operations
used to shift the second attachment table in raw diagram disjoint union.
The canonical semantics are literally `RawShapeCode.shiftAttachment`.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

/-- Proof-carrying shift of one arbitrary binary attachment word. -/
def shiftAttachmentWords :
    Program
      TM2BinaryAttachmentShift.InputWords
      (List Bool)
      TM2BinaryAttachmentShift.inputEncoding
      bitstringEncoding where
  run :=
    TM2BinaryAttachmentShift.shiftWords
  outputSize :=
    TM2BinaryAttachmentShift.shiftWords_polynomialOutputSize
  polytime :=
    TM2BinaryAttachmentShift.shiftWords_polytime

@[simp]
theorem shiftAttachmentWords_run
    (offsets : TM2BinaryAttachmentShift.OffsetWords)
    (entry : List Bool) :
    shiftAttachmentWords.run (offsets, entry) =
      TM2BinaryAttachmentShift.shiftWords
        (offsets, entry) :=
  rfl

/-- Proof-carrying shift of one canonical natural attachment. -/
def shiftAttachment :
    Program
      ((ℕ × ℕ) × ℕ)
      ℕ
      TM2NaturalAttachmentShift.inputEncoding
      natBitEncoding where
  run :=
    TM2NaturalAttachmentShift.shiftAttachment
  outputSize :=
    TM2NaturalAttachmentShift.shiftAttachment_polynomialOutputSize
  polytime :=
    TM2NaturalAttachmentShift.shiftAttachment_polytime

@[simp]
theorem shiftAttachment_run
    (vertexOffset boundaryOffset entry : ℕ) :
    shiftAttachment.run
        ((vertexOffset, boundaryOffset), entry) =
      Undec.Core.Holant.Diagram.RawShapeCode.shiftAttachment
        vertexOffset boundaryOffset entry :=
  rfl

/-- Proof-carrying pointwise shift of an arbitrary binary attachment row. -/
def shiftAttachmentRowWords :
    Program
      (TM2BinaryAttachmentShift.OffsetWords ×
        List (List Bool))
      (List (List Bool))
      TM2BinaryAttachmentShiftRow.inputEncoding
      TM2BinaryAttachmentShiftRow.outputEncoding where
  run :=
    TM2BinaryAttachmentShiftRow.shiftRowWords
  outputSize :=
    TM2BinaryAttachmentShiftRow.shiftRowWords_polynomialOutputSize
  polytime :=
    TM2BinaryAttachmentShiftRow.shiftRowWords_polytime

@[simp]
theorem shiftAttachmentRowWords_run
    (offsets : TM2BinaryAttachmentShift.OffsetWords)
    (entries : List (List Bool)) :
    shiftAttachmentRowWords.run (offsets, entries) =
      entries.map fun entry =>
        TM2BinaryAttachmentShift.shiftWords
          (offsets, entry) :=
  rfl

/-- Proof-carrying pointwise shift of a canonical natural attachment row. -/
def shiftAttachmentRow :
    Program
      ((ℕ × ℕ) × List ℕ)
      (List ℕ)
      TM2NaturalAttachmentShiftRow.inputEncoding
      TM2NaturalAttachmentShiftRow.outputEncoding where
  run :=
    TM2NaturalAttachmentShiftRow.shiftAttachmentRow
  outputSize :=
    TM2NaturalAttachmentShiftRow.shiftAttachmentRow_polynomialOutputSize
  polytime :=
    TM2NaturalAttachmentShiftRow.shiftAttachmentRow_polytime

@[simp]
theorem shiftAttachmentRow_run
    (vertexOffset boundaryOffset : ℕ)
    (entries : List ℕ) :
    shiftAttachmentRow.run
        ((vertexOffset, boundaryOffset), entries) =
      entries.map
        (Undec.Core.Holant.Diagram.RawShapeCode.shiftAttachment
          vertexOffset boundaryOffset) :=
  rfl

end Undec.Core.Holant.Complexity.Structured
