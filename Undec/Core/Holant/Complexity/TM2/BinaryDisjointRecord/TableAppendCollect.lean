module

public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.TableAppendPrepare

/-!
# Port-table-append result collection

The table-append client returns the complete output record tail, not a
fixed field.  Its bits are copied directly into the reverse public output
accumulator before cleanup begins.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord

open Turing
open Undec.Core.Holant.Complexity.TM2Run

noncomputable section

local instance tableAppendCollectInnerKDecidableEq :
    DecidableEq inner.K :=
  inner.kDecidableEq

theorem step_collectTableAppend_cons
    (contents : OuterContents)
    (outerState : OuterState)
    (innerState : inner.σ)
    (bit : Bool)
    (bits outputReverse : List Bool) :
    machine.step
        (cfg (.inl (.collect .appendTable))
          outerState
          { contents with
            outputReverse := outputReverse }
          innerState
          (tableAppendReturnInnerStacks
            (bit :: bits))) =
      some
        (cfg (.inl (.collect .appendTable))
          { outerState with buffer := some bit }
          { contents with
            outputReverse := bit :: outputReverse }
          innerState
          (tableAppendReturnInnerStacks bits)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, collectStatement,
    storeTableAppendOutput]
  rw [recordStacks_update_inner,
    tableAppendReturnInnerStacks_pop]
  rw [recordStacks_update_outer]
  simp [OuterContents.set]
  rfl

theorem step_collectTableAppend_nil
    (contents : OuterContents)
    (outerState : OuterState)
    (innerState : inner.σ)
    (outputReverse : List Bool) :
    machine.step
        (cfg (.inl (.collect .appendTable))
          outerState
          { contents with
            outputReverse := outputReverse }
          innerState
          (tableAppendReturnInnerStacks [])) =
      some
        (cfg
          (.inl
            (.clearFirstScalar .flagCount))
          initialOuterState
          { contents with
            outputReverse := outputReverse }
          inner.initialState emptyInnerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, collectStatement,
    storeTableAppendOutput,
    emptyInnerStacks]
  rw [recordStacks_update_inner,
    emptyInnerStacks_update_empty]
  simp [resetControls]
  rfl

def collectTableAppend_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (innerState : inner.σ)
    (bits outputReverse : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl (.collect .appendTable))
        outerState
        { contents with
          outputReverse := outputReverse }
        innerState
        (tableAppendReturnInnerStacks bits))
      (some
        (cfg
          (.inl
            (.clearFirstScalar .flagCount))
          initialOuterState
          { contents with
            outputReverse :=
              bits.reverse ++ outputReverse }
          inner.initialState emptyInnerStacks))
      (bits.length + 1) := by
  induction bits generalizing outerState
      outputReverse with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_collectTableAppend_nil
            contents outerState innerState
            outputReverse))
  | cons bit bits induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_collectTableAppend_cons
            contents outerState innerState
            bit bits outputReverse)
      have tailRun :=
        induction
          { outerState with buffer := some bit }
          (bit :: outputReverse)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (bits.length + 1)
          _ _ _ firstStep tailRun
      simpa [List.reverse_cons,
        List.append_assoc, Nat.add_assoc] using
        complete

def dispatchCollectTableAppend_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (innerState : inner.σ)
    (first second :
      List (List (List Bool)))
    (outputReverse : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .returnDispatch)
        { outerState with action := .appendTable }
        { contents with
          outputReverse := outputReverse }
        innerState
        (tableAppendReturned (first, second)).stk)
      (some
        (cfg
          (.inl
            (.clearFirstScalar .flagCount))
          initialOuterState
          { contents with
            outputReverse :=
              ((listBitEncoding
                RecordWords.rowEncoding).encode
                  (first ++ second)).reverse ++
                outputReverse }
          inner.initialState emptyInnerStacks))
      (((listBitEncoding
          RecordWords.rowEncoding).encode
            (first ++ second)).length + 2) := by
  have dispatch :=
    evalsToInTime_one machine.step
      (step_returnDispatch
        { contents with
          outputReverse := outputReverse }
        { outerState with action := .appendTable }
        innerState
        (tableAppendReturned (first, second)).stk)
  have collect :=
    collectTableAppend_evalsInTime
      contents
      { outerState with action := .appendTable }
      innerState
      (tableAppendResultBits (first, second))
      outputReverse
  simp only [tableAppendReturned_stk] at dispatch collect
  have complete :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _ dispatch collect
  convert complete using 1
  all_goals simp [tableAppendResultBits_pair]

end

end Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord
