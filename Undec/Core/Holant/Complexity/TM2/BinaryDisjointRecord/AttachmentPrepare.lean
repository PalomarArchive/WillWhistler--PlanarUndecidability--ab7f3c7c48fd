module

public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.Calls

/-!
# Attachment-row-shift input preparation

The attachment shift consumes a nested product:

```text
((first vertex count, first boundary count), second attachment row)
```

This module proves the literal stack construction.  Both retained scalar
words are restored byte-for-byte; the vertex word is copied through both
product frames and the boundary word through the outer frame.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord

open Turing
open Undec.Core.Holant.Complexity.TM2Run

noncomputable section

local instance attachmentPrepareInnerKDecidableEq :
    DecidableEq inner.K :=
  inner.kDecidableEq

/-! ## Second-row restoration -/

def moveAttachmentShift_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (stored accumulated : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl (.moveField .shiftAttachment))
        outerState
        { contents with fieldReverse := stored }
        inner.initialState
        (attachmentShiftInitInnerStacks accumulated))
      (some
        (cfg (.inl .beginAttachmentPrefix)
          { buffer := none,
            action := .shiftAttachment }
          { contents with fieldReverse := [] }
          inner.initialState
          (attachmentShiftInitInnerStacks
            (stored.reverse ++ accumulated))))
      (stored.length + 1) := by
  induction stored generalizing outerState
      accumulated with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_moveAttachmentShift_nil
            contents outerState inner.initialState
            (attachmentShiftInitInnerStacks
              accumulated)))
  | cons bit stored induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_moveAttachmentShift_cons
            contents outerState bit stored
            inner.initialState
            (attachmentShiftInitInnerStacks accumulated)
            (attachmentShiftInputSymbols accumulated))
      rw [attachmentShiftInitInnerStacks_update
        accumulated accumulated] at firstStep
      rw [attachmentShiftInitInnerStacks_push
        bit accumulated] at firstStep
      have tailRun :=
        induction
          { outerState with buffer := some bit }
          (bit :: accumulated)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          _ _ _
          firstStep tailRun
      simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using complete

def beginAttachmentPrefix_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (accumulated : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .beginAttachmentPrefix)
        outerState contents inner.initialState
        (attachmentShiftInitInnerStacks accumulated))
      (some
        (cfg (.inl .buildAttachmentBoundary)
          outerState contents inner.initialState
          (attachmentShiftInitInnerStacks
            (true :: accumulated))))
      1 := by
  have step :=
    evalsToInTime_one machine.step
      (step_beginAttachmentPrefix
        contents outerState inner.initialState
        (attachmentShiftInitInnerStacks accumulated)
        (attachmentShiftInputSymbols accumulated))
  rw [attachmentShiftInitInnerStacks_update
    accumulated accumulated] at step
  rw [attachmentShiftInitInnerStacks_push
    true accumulated] at step
  exact step

/-! ## Boundary-count frame -/

def buildAttachmentBoundary_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (stored scratch accumulated : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .buildAttachmentBoundary)
        outerState
        { contents with
          firstScalar :=
            Function.update contents.firstScalar
              .boundaryCount stored
          retainScratch := scratch }
        inner.initialState
        (attachmentShiftInitInnerStacks accumulated))
      (some
        (cfg (.inl .restoreAttachmentBoundary)
          { outerState with buffer := none }
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                .boundaryCount []
            retainScratch :=
              stored.reverse ++ scratch }
          inner.initialState
          (attachmentShiftInitInnerStacks
            (framedListPayload stored.reverse ++
              accumulated))))
      (stored.length + 1) := by
  induction stored generalizing outerState
      scratch accumulated with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_buildAttachmentBoundary_nil
            contents outerState scratch
            inner.initialState
            (attachmentShiftInitInnerStacks
              accumulated)))
  | cons bit stored induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_buildAttachmentBoundary_cons
            contents outerState bit stored scratch
            inner.initialState
            (attachmentShiftInitInnerStacks accumulated)
            (attachmentShiftInputSymbols accumulated))
      rw [attachmentShiftInitInnerStacks_update
        accumulated accumulated] at firstStep
      rw [attachmentShiftInitInnerStacks_push_two
        false bit accumulated] at firstStep
      have tailRun :=
        induction
          { outerState with buffer := some bit }
          (bit :: scratch)
          (false :: bit :: accumulated)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          _ _ _
          firstStep tailRun
      simpa [List.reverse_cons, framedListPayload_append, List.append_assoc,
        Nat.add_assoc] using complete

def restoreAttachmentBoundary_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (stored restored accumulated : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .restoreAttachmentBoundary)
        outerState
        { contents with
          firstScalar :=
            Function.update contents.firstScalar
              .boundaryCount restored
          retainScratch := stored }
        inner.initialState
        (attachmentShiftInitInnerStacks accumulated))
      (some
        (cfg (.inl .buildAttachmentVertex)
          { outerState with buffer := none }
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                .boundaryCount
                (stored.reverse ++ restored)
            retainScratch := [] }
          inner.initialState
          (attachmentShiftInitInnerStacks
            (false :: true :: accumulated))))
      (stored.length + 1) := by
  induction stored generalizing outerState
      restored with
  | nil =>
      have step :=
        evalsToInTime_one machine.step
          (step_restoreAttachmentBoundary_nil
            { contents with
              firstScalar :=
                Function.update contents.firstScalar
                  .boundaryCount restored }
            outerState inner.initialState
            (attachmentShiftInitInnerStacks accumulated)
            (attachmentShiftInputSymbols accumulated))
      rw [attachmentShiftInitInnerStacks_update
        accumulated accumulated] at step
      rw [attachmentShiftInitInnerStacks_push_two
        false true accumulated] at step
      simpa using step
  | cons bit stored induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_restoreAttachmentBoundary_cons
            contents outerState bit stored restored
            inner.initialState
            (attachmentShiftInitInnerStacks
              accumulated))
      have tailRun :=
        induction
          { outerState with buffer := some bit }
          (bit :: restored)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          _ _ _ firstStep tailRun
      simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using complete

/-! ## Vertex-count double frame -/

def buildAttachmentVertex_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (stored scratch accumulated : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .buildAttachmentVertex)
        outerState
        { contents with
          firstScalar :=
            Function.update contents.firstScalar
              .vertexCount stored
          retainScratch := scratch }
        inner.initialState
        (attachmentShiftInitInnerStacks accumulated))
      (some
        (cfg (.inl .restoreAttachmentVertex)
          { outerState with buffer := none }
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                .vertexCount []
            retainScratch :=
              stored.reverse ++ scratch }
          inner.initialState
          (attachmentShiftInitInnerStacks
            (framedListPayload
                (framedListPayload stored.reverse) ++
              accumulated))))
      (stored.length + 1) := by
  induction stored generalizing outerState
      scratch accumulated with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_buildAttachmentVertex_nil
            contents outerState scratch
            inner.initialState
            (attachmentShiftInitInnerStacks
              accumulated)))
  | cons bit stored induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_buildAttachmentVertex_cons
            contents outerState bit stored scratch
            inner.initialState
            (attachmentShiftInitInnerStacks accumulated)
            (attachmentShiftInputSymbols accumulated))
      rw [attachmentShiftInitInnerStacks_update
        accumulated accumulated] at firstStep
      rw [attachmentShiftInitInnerStacks_push_four
        false false false bit accumulated] at firstStep
      have tailRun :=
        induction
          { outerState with buffer := some bit }
          (bit :: scratch)
          (false :: false :: false :: bit ::
            accumulated)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          _ _ _
          firstStep tailRun
      simpa [List.reverse_cons, framedListPayload_append, List.append_assoc,
        Nat.add_assoc] using complete

def restoreAttachmentVertex_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (stored restored : List Bool)
    (accumulated : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .restoreAttachmentVertex)
        outerState
        { contents with
          firstScalar :=
            Function.update contents.firstScalar
              .vertexCount restored
          retainScratch := stored }
        inner.initialState
        (attachmentShiftInitInnerStacks accumulated))
      (some
        (cfg (.inr attachmentShiftMainLabel)
          { outerState with buffer := none }
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                .vertexCount
                (stored.reverse ++ restored)
            retainScratch := [] }
          inner.initialState
          (attachmentShiftInitInnerStacks accumulated)))
      (stored.length + 1) := by
  induction stored generalizing outerState
      restored with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_restoreAttachmentVertex_nil
            { contents with
              firstScalar :=
                Function.update contents.firstScalar
                  .vertexCount restored }
            outerState inner.initialState
            (attachmentShiftInitInnerStacks
              accumulated)))
  | cons bit stored induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_restoreAttachmentVertex_cons
            contents outerState bit stored restored
            inner.initialState
            (attachmentShiftInitInnerStacks
              accumulated))
      have tailRun :=
        induction
          { outerState with buffer := some bit }
          (bit :: restored)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          _ _ _ firstStep tailRun
      simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using complete

/-! ## Complete nested-product boundary -/

def prepareAttachmentShiftWords_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (vertex boundary rowWord : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl (.moveField .shiftAttachment))
        outerState
        { contents with
          firstScalar :=
            Function.update
              (Function.update contents.firstScalar
                .vertexCount vertex.reverse)
              .boundaryCount boundary.reverse
          retainScratch := []
          fieldReverse := rowWord.reverse }
        inner.initialState emptyInnerStacks)
      (some
        (cfg (.inr attachmentShiftMainLabel)
          { buffer := none,
            action := .shiftAttachment }
          { contents with
            firstScalar :=
              Function.update
                (Function.update contents.firstScalar
                  .vertexCount vertex.reverse)
                .boundaryCount boundary.reverse
            retainScratch := []
            fieldReverse := [] }
          inner.initialState
          (attachmentShiftInitInnerStacks
            (productFirstFrame
                (productFirstFrame vertex ++ boundary) ++
              rowWord))))
      (rowWord.length +
        2 * boundary.length +
        2 * vertex.length + 6) := by
  have move :=
    moveAttachmentShift_evalsInTime
      { contents with
        firstScalar :=
          Function.update
            (Function.update contents.firstScalar
              .vertexCount vertex.reverse)
            .boundaryCount boundary.reverse
        retainScratch := [] }
      outerState rowWord.reverse []
  have begin :=
    beginAttachmentPrefix_evalsInTime
      { contents with
        firstScalar :=
          Function.update
            (Function.update contents.firstScalar
              .vertexCount vertex.reverse)
            .boundaryCount boundary.reverse
        retainScratch := []
        fieldReverse := [] }
      { buffer := none,
        action := .shiftAttachment }
      rowWord
  have buildBoundary :=
    buildAttachmentBoundary_evalsInTime
      { contents with
        firstScalar :=
          Function.update contents.firstScalar
            .vertexCount vertex.reverse
        fieldReverse := [] }
      { buffer := none,
        action := .shiftAttachment }
      boundary.reverse [] (true :: rowWord)
  have restoreBoundary :=
    restoreAttachmentBoundary_evalsInTime
      { contents with
        firstScalar :=
          Function.update contents.firstScalar
            .vertexCount vertex.reverse
        fieldReverse := [] }
      { buffer := none,
        action := .shiftAttachment }
      boundary []
      (framedListPayload boundary ++
        true :: rowWord)
  have buildVertex :=
    buildAttachmentVertex_evalsInTime
      { contents with
        firstScalar :=
          Function.update contents.firstScalar
            .boundaryCount boundary.reverse
        fieldReverse := [] }
      { buffer := none,
        action := .shiftAttachment }
      vertex.reverse []
      (false :: true ::
        framedListPayload boundary ++
          true :: rowWord)
  have restoreVertex :=
    restoreAttachmentVertex_evalsInTime
      { contents with
        firstScalar :=
          Function.update contents.firstScalar
            .boundaryCount boundary.reverse
        fieldReverse := [] }
      { buffer := none,
        action := .shiftAttachment }
      vertex []
      (framedListPayload
          (framedListPayload vertex) ++
        false :: true ::
          framedListPayload boundary ++
            true :: rowWord)
  simp only [List.reverse_reverse, List.append_nil, List.append_assoc,
    Function.update_comm (by decide : ScalarField.vertexCount ≠ ScalarField.boundaryCount)]
    at move begin buildBoundary restoreBoundary buildVertex restoreVertex
  have firstTwo :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      move
      begin
  have firstThree :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      firstTwo
      buildBoundary
  have firstFour :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      firstThree
      restoreBoundary
  have firstFive :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      firstFour
      buildVertex
  have complete :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      firstFive
      restoreVertex
  convert complete using 1
  all_goals simp [
    Function.update_comm
      (by decide :
        ScalarField.vertexCount ≠
          ScalarField.boundaryCount),
    TM2BinaryAttachmentShift.productFirstFrame_eq_payload_append,
    framedListPayload_append,
    List.append_assoc]
  omega

def prepareAttachmentShift_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (vertex boundary : List Bool)
    (row : List (List Bool)) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl (.moveField .shiftAttachment))
        outerState
        { contents with
          firstScalar :=
            Function.update
              (Function.update contents.firstScalar
                .vertexCount vertex.reverse)
              .boundaryCount boundary.reverse
          retainScratch := []
          fieldReverse :=
            (RecordWords.rowEncoding.encode row).reverse }
        inner.initialState emptyInnerStacks)
      (some
        (cfg (.inr attachmentShiftMainLabel)
          { buffer := none,
            action := .shiftAttachment }
          { contents with
            firstScalar :=
              Function.update
                (Function.update contents.firstScalar
                  .vertexCount vertex.reverse)
                .boundaryCount boundary.reverse
            retainScratch := []
            fieldReverse := [] }
          inner.initialState
          (attachmentShiftEntry
            ((vertex, boundary), row)).stk))
      ((RecordWords.rowEncoding.encode row).length +
        2 * boundary.length +
        2 * vertex.length + 6) := by
  simpa [attachmentShiftEntry_stk,
    attachmentShiftInputBits_pair] using
    (prepareAttachmentShiftWords_evalsInTime
      contents outerState vertex boundary
      (RecordWords.rowEncoding.encode row))

end

end Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord
