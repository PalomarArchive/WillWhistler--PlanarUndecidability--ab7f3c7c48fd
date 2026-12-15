module

public import Undec.Core.Holant.Complexity.TM2.BinaryBoundaryRecord.Collect

/-!
# Complete changed-field runs

This module is the composition boundary for the two non-copying fields of
the fixed record.  Each theorem starts at an outer field frame and ends at
the next fixed-record phase.  The proof exposes every host pass and treats
the two imported polynomial-time machines only through their public run
theorems.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryBoundaryRecord

open Turing
open Undec.Core.Holant.Complexity.TM2Run

noncomputable section

/-! ## Return-word bridges -/

@[simp]
theorem attachmentReturned_stacks
    (words : List Bool × List (List Bool)) :
    (attachmentReturned words).stk =
      firstReturnInnerStacks
        (attachmentResultBits words) :=
  rfl

@[simp]
theorem boundaryReturned_stacks
    (row : List (List Bool)) :
    (boundaryReturned row).stk =
      secondReturnInnerStacks
        (boundaryResultBits row) :=
  rfl

@[simp]
theorem attachmentResult_frame
    (words : List Bool × List (List Bool)) :
    framedListPayload (attachmentResultBits words) ++
        [true, false] =
      RecordWords.fieldFrame
        (TM2BinaryAttachmentRowMap.reflectAttachmentRowWords
          words) :=
  rfl

@[simp]
theorem boundaryResult_frame
    (row : List (List Bool)) :
    framedListPayload (boundaryResultBits row) ++
        [true, false] =
      RecordWords.fieldFrame row.reverse :=
  rfl

/-! ## Exact costs -/

/-- Exact sum of the six host/imported phases used to transform the
attachment row.  Keeping the summands visible makes the complexity proof
and a manual transition audit agree phase-for-phase. -/
def attachmentFieldTime
    (boundary : List Bool)
    (row : List (List Bool)) : ℕ :=
  (RecordWords.rowEncoding.size row + 1) +
    ((RecordWords.rowEncoding.encode row).length + 1) +
    (2 * boundary.length + 3) +
    (attachmentWitness.time.eval
      (TM2BinaryAttachmentRow.inputEncoding.encode
        (boundary, row)).length + 1) +
    1 +
    (attachmentResultBits (boundary, row)).length + 1

/-- Exact sum of the five host/imported phases used to reverse the
boundary-flag row. -/
def boundaryFieldTime
    (row : List (List Bool)) : ℕ :=
  (RecordWords.rowEncoding.size row + 1) +
    ((RecordWords.rowEncoding.encode row).length + 1) +
    boundaryWitness.time.eval
      (RecordWords.rowEncoding.encode row).length +
    1 +
    (boundaryResultBits row).length + 1

/-! ## Attachment row -/

/-- Unframe the attachment row, restore its word order, prepend the retained
boundary word, invoke the completed attachment-row machine, and reframe its
result. -/
def attachmentField_evalsInTime
    (outerState : OuterState)
    (boundary : List Bool)
    (row : List (List Bool))
    (input outputReverse output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl (.transformField .attachment))
        outerState
        (RecordWords.fieldFrame row ++ input)
        boundary.reverse [] []
        outputReverse output
        inner.initialState emptyInnerStacks)
      (some
        (cfg (.inl (.copyField .pairing))
          initialOuterState input
          boundary.reverse [] []
          ((RecordWords.fieldFrame
              (TM2BinaryAttachmentRowMap.reflectAttachmentRowWords
                (boundary, row))).reverse ++
            outputReverse)
          output inner.initialState
          emptyInnerStacks))
      (attachmentFieldTime boundary row) := by
  have unframe :=
    unframeCanonicalField_evalsInTime
      .attachment outerState row input
      boundary.reverse [] [] outputReverse output
      inner.initialState emptyInnerStacks
  have moved :=
    moveAttachment_evalsInTime
      { buffer := none, action := .attachment }
      (RecordWords.rowEncoding.encode row).reverse
      [] input boundary.reverse [] outputReverse output
  have prepared :=
    prepareAttachment_evalsInTime
      { buffer := none, action := .attachment }
      boundary
      (RecordWords.rowEncoding.encode row)
      input outputReverse output
  have called :=
    attachmentCall_evalsInTime
      { buffer := none, action := .attachment }
      (boundary, row) input boundary.reverse
      [] [] outputReverse output
  have dispatched :=
    evalsToInTime_one machine.step
      (step_collect_dispatch_attachment
        none input boundary.reverse [] []
        outputReverse output
        (attachmentReturned (boundary, row)).var
        (attachmentReturned (boundary, row)).stk)
  have collected :=
    collectAttachment_evalsInTime
      { buffer := none, action := .attachment }
      (attachmentReturned (boundary, row)).var
      (attachmentResultBits (boundary, row))
      input boundary.reverse [] []
      outputReverse output
  simp only [List.reverse_reverse, List.append_nil, firstInitInnerStacks_nil]
    at unframe moved prepared
  simp only [TM2BinaryAttachmentRow.inputEncoding, prodBitEncoding_encode,
    bitstringEncoding_encode] at called
  have firstTwo :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _ unframe
      moved
  have firstThree :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      firstTwo
      prepared
  have firstFour :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      firstThree
      called
  have firstFive :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      firstFour
      dispatched
  have complete :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      firstFive
      collected
  simpa [attachmentFieldTime, TM2BinaryAttachmentRow.inputEncoding,
    prodBitEncoding_encode, bitstringEncoding_encode, List.length_reverse,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

/-! ## Boundary-flag row -/

/-- Unframe the boundary-flag row, restore its word order, invoke the
completed framed-list reversal machine, and reframe the reversed row. -/
def transformBoundaryField_evalsInTime
    (outerState : OuterState)
    (row : List (List Bool))
    (input boundaryReverse outputReverse output :
      List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl (.transformField .boundaryFlag))
        outerState
        (RecordWords.fieldFrame row ++ input)
        boundaryReverse [] []
        outputReverse output
        inner.initialState emptyInnerStacks)
      (some
        (cfg (.inl .copyTail)
          initialOuterState input
          boundaryReverse [] []
          ((RecordWords.fieldFrame row.reverse).reverse ++
            outputReverse)
          output inner.initialState
          emptyInnerStacks))
      (boundaryFieldTime row) := by
  have unframe :=
    unframeCanonicalField_evalsInTime
      .boundaryFlag outerState row input
      boundaryReverse [] [] outputReverse output
      inner.initialState emptyInnerStacks
  have moved :=
    moveBoundary_evalsInTime
      { buffer := none, action := .boundaryFlag }
      (RecordWords.rowEncoding.encode row).reverse
      [] input boundaryReverse [] outputReverse output
  have called :=
    boundaryCall_evalsInTime
      { buffer := none, action := .boundaryFlag }
      row input boundaryReverse [] []
      outputReverse output
  have dispatched :=
    evalsToInTime_one machine.step
      (step_collect_dispatch_boundary
        none input boundaryReverse [] []
        outputReverse output
        (boundaryReturned row).var
        (boundaryReturned row).stk)
  have collected :=
    collectBoundary_evalsInTime
      { buffer := none, action := .boundaryFlag }
      (boundaryReturned row).var
      (boundaryResultBits row)
      input boundaryReverse [] []
      outputReverse output
  simp only [List.reverse_reverse, List.append_nil, secondInitInnerStacks_nil]
    at unframe moved called
  have firstTwo :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _ unframe
      moved
  have firstThree :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      firstTwo
      called
  have firstFour :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      firstThree
      dispatched
  have complete :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      firstFour
      collected
  simpa [boundaryFieldTime,
    List.length_reverse,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

end

end Undec.Core.Holant.Complexity.TM2BinaryBoundaryRecord
