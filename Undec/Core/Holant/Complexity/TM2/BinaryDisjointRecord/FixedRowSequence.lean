module

public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.AttachmentField
public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.OffsetRowField
public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.ArityField

/-!
# Four fixed-row sequence for disjoint union

This module composes the complete attachment, pairing, arity, and
boundary-flag pipelines in record order.  Its endpoint is the untouched
second port-table tail, with all four canonical row fields accumulated
literally and the retained-first invariant unchanged.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord

open Turing

noncomputable section

def attachmentOutputRow
    (first second : RecordWords) :
    List (List Bool) :=
  first.attach ++
    TM2BinaryAttachmentShiftRow.shiftRowWords
      ((first.vertexCount, first.boundaryCount),
        second.attach)

def pairingOutputRow
    (first second : RecordWords) :
    List (List Bool) :=
  first.pairing ++
    TM2BinaryAdditionRow.addOffsetWords
      (first.flagCount, second.pairing)

def arityOutputRow
    (first second : RecordWords) :
    List (List Bool) :=
  first.arity ++ second.arity

def boundaryFlagOutputRow
    (first second : RecordWords) :
    List (List Bool) :=
  first.boundaryFlag ++
    TM2BinaryAdditionRow.addOffsetWords
      (first.flagCount, second.boundaryFlag)

def fixedRowOutputPrefix
    (first second : RecordWords) : List Bool :=
  RecordWords.fieldFrame
      (attachmentOutputRow first second) ++
    RecordWords.fieldFrame
      (pairingOutputRow first second) ++
    RecordWords.fieldFrame
      (arityOutputRow first second) ++
    RecordWords.fieldFrame
      (boundaryFlagOutputRow first second)

def fixedRowSequenceTime
    (first second : RecordWords) : ℕ :=
  attachmentFieldTime first second +
    offsetRowFieldTime first second .pairing +
    arityFieldTime first second +
    offsetRowFieldTime first second .boundaryFlag

def fixedRowSequence_evalsInTime
    (base : OuterContents)
    (outerState : OuterState)
    (first second : RecordWords)
    (outputReverse : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl (.readSecondRow .attach))
        outerState
        (FirstStorage.contents base first
          (FirstStorage.rowTableSuffix second)
          [] outputReverse)
        inner.initialState emptyInnerStacks)
      (some
        (cfg (.inl .readSecondPort)
          initialOuterState
          (FirstStorage.contents base first
            (RecordWords.tailEncoding second)
            []
            ((fixedRowOutputPrefix
                first second).reverse ++
              outputReverse))
          inner.initialState emptyInnerStacks))
      (fixedRowSequenceTime first second) := by
  have attachment :=
    attachmentField_evalsInTime
      base outerState first second
      (RecordWords.fieldFrame second.pairing ++
        RecordWords.fieldFrame second.arity ++
        RecordWords.fieldFrame second.boundaryFlag ++
        RecordWords.tailEncoding second)
      outputReverse
  have pairing :=
    offsetRowField_evalsInTime
      base initialOuterState first second
      .pairing
      (RecordWords.fieldFrame second.arity ++
        RecordWords.fieldFrame second.boundaryFlag ++
        RecordWords.tailEncoding second)
      ((RecordWords.fieldFrame
          (attachmentOutputRow
            first second)).reverse ++
        outputReverse)
  have arity :=
    arityField_evalsInTime
      base initialOuterState first second
      (RecordWords.fieldFrame second.boundaryFlag ++
        RecordWords.tailEncoding second)
      ((RecordWords.fieldFrame
          (pairingOutputRow
            first second)).reverse ++
        (RecordWords.fieldFrame
          (attachmentOutputRow
            first second)).reverse ++
          outputReverse)
  have boundary :=
    offsetRowField_evalsInTime
      base initialOuterState first second
      .boundaryFlag
      (RecordWords.tailEncoding second)
      ((RecordWords.fieldFrame
          (arityOutputRow
            first second)).reverse ++
        (RecordWords.fieldFrame
          (pairingOutputRow
            first second)).reverse ++
          (RecordWords.fieldFrame
            (attachmentOutputRow
              first second)).reverse ++
            outputReverse)
  simp only [offsetRowTarget, afterRowAppend, attachmentOutputRow, pairingOutputRow,
    arityOutputRow, FirstStorage.row, List.append_assoc] at attachment pairing arity boundary
  have firstTwo :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      attachment
      pairing
  have firstThree :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      firstTwo
      arity
  have complete :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      firstThree
      boundary
  simpa [fixedRowSequenceTime,
    fixedRowOutputPrefix,
    FirstStorage.rowTableSuffix,
    attachmentOutputRow, pairingOutputRow,
    arityOutputRow, boundaryFlagOutputRow,
    List.reverse_append, List.append_assoc,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

end

end Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord
