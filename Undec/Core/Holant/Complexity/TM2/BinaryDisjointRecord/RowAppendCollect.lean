module

public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.RowAppendPrepare

/-!
# Flat-row-append result collection

This module proves the return half of a flat-row append call.  The client's
already-encoded result row is wrapped in exactly one outer record-field
frame, accumulated in reverse output order, and the complete nested client
state is erased before control advances.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord

open Turing
open Undec.Core.Holant.Complexity.TM2Run

noncomputable section

local instance rowAppendCollectInnerKDecidableEq :
    DecidableEq inner.K :=
  inner.kDecidableEq

/-! ## Local collection transitions -/

/-- Pop one translated row-result bit and prepend its reversed outer
payload token to the output accumulator. -/
theorem step_collectRowAppend_cons
    (contents : OuterContents)
    (outerState : OuterState)
    (field : RowField)
    (innerState : inner.σ)
    (bit : Bool) (bits outputReverse : List Bool) :
    machine.step
        (cfg
          (.inl (.collect (.appendRow field)))
          outerState
          { contents with
            outputReverse := outputReverse }
          innerState
          (rowAppendReturnInnerStacks
            (bit :: bits))) =
      some
        (cfg
          (.inl (.collect (.appendRow field)))
          { outerState with buffer := some bit }
          { contents with
            outputReverse :=
              bit :: false :: outputReverse }
          innerState
          (rowAppendReturnInnerStacks bits)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, collectStatement,
    storeRowAppendOutput, pushOutputBits]
  rw [recordStacks_update_inner,
    rowAppendReturnInnerStacks_pop]
  repeat rw [recordStacks_update_outer]
  simp [OuterContents.set]
  rfl

/-- Exhausting the encoded row result adds the outer field separator,
resets both finite controls, and advances to the next record field. -/
theorem step_collectRowAppend_nil
    (contents : OuterContents)
    (outerState : OuterState)
    (field : RowField)
    (innerState : inner.σ)
    (outputReverse : List Bool) :
    machine.step
        (cfg
          (.inl (.collect (.appendRow field)))
          outerState
          { contents with
            outputReverse := outputReverse }
          innerState
          (rowAppendReturnInnerStacks [])) =
      some
        (cfg (.inl (afterRowAppend field))
          initialOuterState
          { contents with
            outputReverse :=
              [false, true] ++ outputReverse }
          inner.initialState emptyInnerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, collectStatement,
    storeRowAppendOutput, pushOutputBits,
    emptyInnerStacks]
  rw [recordStacks_update_inner,
    emptyInnerStacks_update_empty]
  repeat rw [recordStacks_update_outer]
  simp [OuterContents.set]
  rfl

/-! ## Exact encoded-word collection -/

/-- Collect an arbitrary already-encoded result row and wrap it in exactly
one outer field frame. -/
def collectRowAppendBits_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (field : RowField)
    (innerState : inner.σ)
    (bits outputReverse : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl (.collect (.appendRow field)))
        outerState
        { contents with
          outputReverse := outputReverse }
        innerState
        (rowAppendReturnInnerStacks bits))
      (some
        (cfg (.inl (afterRowAppend field))
          initialOuterState
          { contents with
            outputReverse :=
              (framedListPayload bits ++
                [true, false]).reverse ++
                outputReverse }
          inner.initialState emptyInnerStacks))
      (bits.length + 1) := by
  induction bits generalizing outerState
      outputReverse with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_collectRowAppend_nil
            contents outerState field innerState
            outputReverse))
  | cons bit bits induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_collectRowAppend_cons
            contents outerState field innerState
            bit bits outputReverse)
      have tailRun :=
        induction
          { outerState with buffer := some bit }
          (bit :: false :: outputReverse)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (bits.length + 1)
          _ _ _ firstStep tailRun
      simpa [List.reverse_append,
        List.append_assoc, Nat.add_assoc] using
        complete

/-- Dispatch and collect an arbitrary already-encoded row result. -/
def dispatchCollectRowAppendBits_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (field : RowField)
    (innerState : inner.σ)
    (bits outputReverse : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .returnDispatch)
        { outerState with
          action := .appendRow field }
        { contents with
          outputReverse := outputReverse }
        innerState
        (rowAppendReturnInnerStacks bits))
      (some
        (cfg (.inl (afterRowAppend field))
          initialOuterState
          { contents with
            outputReverse :=
              (framedListPayload bits ++
                [true, false]).reverse ++
                outputReverse }
          inner.initialState emptyInnerStacks))
      (bits.length + 2) := by
  have dispatch :=
    evalsToInTime_one machine.step
      (step_returnDispatch
        { contents with
          outputReverse := outputReverse }
        { outerState with
          action := .appendRow field }
        innerState
        (rowAppendReturnInnerStacks bits))
  have collect :=
    collectRowAppendBits_evalsInTime
      contents
      { outerState with
        action := .appendRow field }
      field innerState bits outputReverse
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step 1 (bits.length + 1)
      _ _ _ dispatch collect
  simpa [Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

/-- Dispatch and collect the semantic result of one genuine row-append
call, producing its literal canonical field frame. -/
def dispatchCollectRowAppend_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (field : RowField)
    (innerState : inner.σ)
    (first second : List (List Bool))
    (outputReverse : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .returnDispatch)
        { outerState with
          action := .appendRow field }
        { contents with
          outputReverse := outputReverse }
        innerState
        (rowAppendReturned (first, second)).stk)
      (some
        (cfg (.inl (afterRowAppend field))
          initialOuterState
          { contents with
            outputReverse :=
              (RecordWords.fieldFrame
                (first ++ second)).reverse ++
                outputReverse }
          inner.initialState emptyInnerStacks))
      ((RecordWords.rowEncoding.encode
          (first ++ second)).length + 2) := by
  simpa [rowAppendReturned_stk,
    rowAppendResultBits_pair,
    TM2BinaryShapeRecord.RecordWords.fieldFrame_eq_payload] using
    (dispatchCollectRowAppendBits_evalsInTime
      contents outerState field innerState
      (RecordWords.rowEncoding.encode
        (first ++ second))
      outputReverse)

end

end Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord
