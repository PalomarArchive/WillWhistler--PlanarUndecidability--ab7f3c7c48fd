module

public import Undec.Core.Holant.Complexity.Structured.Definition
public import Undec.Core.Holant.Complexity.TM2.BinaryAttachmentRowMap
public import Undec.Core.Holant.Complexity.TM2.NaturalAttachmentRow

/-!
# Structured shared-bound attachment-row transformation

This module is the proof-carrying registration layer above the custom row
host. `reverseMappedAttachmentRowWords` exposes the host's literal
first-phase semantics. `reflectAttachmentRowWords` exposes the
order-preserving composition already proved at the raw TM2 layer.

Keeping this file separate means that an audit of the custom host need not
inspect generic composition internals, while a client of the completed
operation need not see the host's reverse-output invariant.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

/-- Proof-carrying first phase: transform every raw attachment word and
return the mapped row in reverse order. -/
def reverseMappedAttachmentRowWords :
    Program
      (List Bool × List (List Bool))
      (List (List Bool))
      TM2BinaryAttachmentRow.inputEncoding
      TM2BinaryAttachmentRow.outputEncoding where
  run :=
    TM2BinaryAttachmentRow.reverseMappedRowWords
  outputSize :=
    TM2BinaryAttachmentRow.reverseMappedRowWords_polynomialOutputSize
  polytime :=
    TM2BinaryAttachmentRow.reverseMappedRowWords_polytime

@[simp]
theorem reverseMappedAttachmentRowWords_run
    (boundary : List Bool)
    (entries : List (List Bool)) :
    reverseMappedAttachmentRowWords.run
        (boundary, entries) =
      (entries.map fun entry =>
        TM2BinaryAttachmentRow.reflectedEntry
          boundary entry).reverse :=
  rfl

/-- Proof-carrying order-preserving transformation of a complete raw
attachment row under one shared boundary word. -/
def reflectAttachmentRowWords :
    Program
      (List Bool × List (List Bool))
      (List (List Bool))
      TM2BinaryAttachmentRow.inputEncoding
      TM2BinaryAttachmentRow.outputEncoding where
  run :=
    TM2BinaryAttachmentRowMap.reflectAttachmentRowWords
  outputSize :=
    TM2BinaryAttachmentRowMap.reflectAttachmentRowWords_polynomialOutputSize
  polytime :=
    TM2BinaryAttachmentRowMap.reflectAttachmentRowWords_polytime

@[simp]
theorem reflectAttachmentRowWords_run
    (boundary : List Bool)
    (entries : List (List Bool)) :
    reflectAttachmentRowWords.run
        (boundary, entries) =
      entries.map fun entry =>
        TM2BinaryAttachmentRow.reflectedEntry
          boundary entry :=
  rfl

/-- Proof-carrying canonical natural attachment-row transformation. -/
def reflectAttachmentRow :
    Program
      (ℕ × List ℕ)
      (List ℕ)
      TM2NaturalAttachmentRow.inputEncoding
      TM2NaturalAttachmentRow.outputEncoding where
  run :=
    TM2NaturalAttachmentRow.reflectAttachmentRow
  outputSize :=
    TM2NaturalAttachmentRow.reflectAttachmentRow_polynomialOutputSize
  polytime :=
    TM2NaturalAttachmentRow.reflectAttachmentRow_polytime

@[simp]
theorem reflectAttachmentRow_run
    (boundaryCount : ℕ)
    (entries : List ℕ) :
    reflectAttachmentRow.run
        (boundaryCount, entries) =
      entries.map fun entry =>
        TM2NaturalAttachmentReflection.reflectAttachment
          (boundaryCount, entry) :=
  rfl

end Undec.Core.Holant.Complexity.Structured
