module

public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.AttachmentPrepare

/-!
# Attachment-row-shift result collection

The attachment-shift client returns an encoded transformed row.  This
module proves that it is collected into the caller's reverse work stack,
the nested client state is erased, and the retained-first attachment append
phase is selected.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord

open Turing
open Undec.Core.Holant.Complexity.TM2Run

noncomputable section

local instance attachmentCollectInnerKDecidableEq :
    DecidableEq inner.K :=
  inner.kDecidableEq

/-! ## Local collection transitions -/

theorem step_collectAttachmentShift_cons
    (contents : OuterContents)
    (outerState : OuterState)
    (innerState : inner.σ)
    (bit : Bool)
    (bits fieldReverse : List Bool) :
    machine.step
        (cfg
          (.inl (.collect .shiftAttachment))
          outerState
          { contents with
            fieldReverse := fieldReverse }
          innerState
          (attachmentShiftReturnInnerStacks
            (bit :: bits))) =
      some
        (cfg
          (.inl (.collect .shiftAttachment))
          { outerState with buffer := some bit }
          { contents with
            fieldReverse := bit :: fieldReverse }
          innerState
          (attachmentShiftReturnInnerStacks bits)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, collectStatement,
    storeAttachmentShiftOutput]
  rw [recordStacks_update_inner,
    attachmentShiftReturnInnerStacks_pop]
  rw [recordStacks_update_outer]
  simp [OuterContents.set]
  rfl

theorem step_collectAttachmentShift_nil
    (contents : OuterContents)
    (outerState : OuterState)
    (innerState : inner.σ)
    (fieldReverse : List Bool) :
    machine.step
        (cfg
          (.inl (.collect .shiftAttachment))
          outerState
          { contents with
            fieldReverse := fieldReverse }
          innerState
          (attachmentShiftReturnInnerStacks [])) =
      some
        (cfg
          (.inl
            (.moveField
              (.appendRow .attach)))
          initialOuterState
          { contents with
            fieldReverse := fieldReverse }
          inner.initialState emptyInnerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, collectStatement,
    storeAttachmentShiftOutput,
    emptyInnerStacks]
  rw [recordStacks_update_inner,
    emptyInnerStacks_update_empty]
  simp [resetControls]
  rfl

/-! ## Exact intermediate-row collection -/

def collectAttachmentShift_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (innerState : inner.σ)
    (bits fieldReverse : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl (.collect .shiftAttachment))
        outerState
        { contents with
          fieldReverse := fieldReverse }
        innerState
        (attachmentShiftReturnInnerStacks bits))
      (some
        (cfg
          (.inl
            (.moveField
              (.appendRow .attach)))
          initialOuterState
          { contents with
            fieldReverse :=
              bits.reverse ++ fieldReverse }
          inner.initialState emptyInnerStacks))
      (bits.length + 1) := by
  induction bits generalizing outerState
      fieldReverse with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_collectAttachmentShift_nil
            contents outerState innerState
            fieldReverse))
  | cons bit bits induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_collectAttachmentShift_cons
            contents outerState innerState
            bit bits fieldReverse)
      have tailRun :=
        induction
          { outerState with buffer := some bit }
          (bit :: fieldReverse)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (bits.length + 1)
          _ _ _ firstStep tailRun
      simpa [List.reverse_cons,
        List.append_assoc, Nat.add_assoc] using
        complete

def dispatchCollectAttachmentShift_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (innerState : inner.σ)
    (vertex boundary : List Bool)
    (row : List (List Bool))
    (fieldReverse : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .returnDispatch)
        { outerState with
          action := .shiftAttachment }
        { contents with
          fieldReverse := fieldReverse }
        innerState
        (attachmentShiftReturned
          ((vertex, boundary), row)).stk)
      (some
        (cfg
          (.inl
            (.moveField
              (.appendRow .attach)))
          initialOuterState
          { contents with
            fieldReverse :=
              (RecordWords.rowEncoding.encode
                (TM2BinaryAttachmentShiftRow.shiftRowWords
                  ((vertex, boundary), row))).reverse ++
                fieldReverse }
          inner.initialState emptyInnerStacks))
      ((RecordWords.rowEncoding.encode
          (TM2BinaryAttachmentShiftRow.shiftRowWords
            ((vertex, boundary), row))).length + 2) := by
  have dispatch :=
    evalsToInTime_one machine.step
      (step_returnDispatch
        { contents with
          fieldReverse := fieldReverse }
        { outerState with
          action := .shiftAttachment }
        innerState
        (attachmentShiftReturned
          ((vertex, boundary), row)).stk)
  have collect :=
    collectAttachmentShift_evalsInTime
      contents
      { outerState with
        action := .shiftAttachment }
      innerState
      (attachmentShiftResultBits
        ((vertex, boundary), row))
      fieldReverse
  simp only [attachmentShiftReturned_stk] at dispatch collect
  have complete :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _ dispatch collect
  convert complete using 1
  all_goals simp [attachmentShiftResultBits_pair]

end

end Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord
