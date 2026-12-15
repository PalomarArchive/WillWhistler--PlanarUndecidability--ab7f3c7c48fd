module

public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.RowOffsetPrepare

/-!
# Flat-row-offset result collection

The row-offset client does not emit a public field directly.  Its encoded
result row is returned to the caller's common reverse work stack, after
which the reusable flat-row append phase is selected.  This module proves
that intermediate boundary exactly.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord

open Turing
open Undec.Core.Holant.Complexity.TM2Run

noncomputable section

local instance rowOffsetCollectInnerKDecidableEq :
    DecidableEq inner.K :=
  inner.kDecidableEq

/-! ## Local collection transitions -/

/-- Pop one translated offset-row result bit into the caller's reverse work
stack. -/
theorem step_collectRowOffset_cons
    (contents : OuterContents)
    (outerState : OuterState)
    (field : OffsetRowField)
    (innerState : inner.σ)
    (bit : Bool)
    (bits fieldReverse : List Bool) :
    machine.step
        (cfg
          (.inl (.collect (.offsetRow field)))
          outerState
          { contents with
            fieldReverse := fieldReverse }
          innerState
          (rowOffsetReturnInnerStacks
            (bit :: bits))) =
      some
        (cfg
          (.inl (.collect (.offsetRow field)))
          { outerState with buffer := some bit }
          { contents with
            fieldReverse := bit :: fieldReverse }
          innerState
          (rowOffsetReturnInnerStacks bits)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, collectStatement,
    storeRowOffsetOutput]
  rw [recordStacks_update_inner,
    rowOffsetReturnInnerStacks_pop]
  rw [recordStacks_update_outer]
  simp [OuterContents.set]
  rfl

/-- Exhausting the offset-row result resets both controls and selects the
corresponding flat-row append action. -/
theorem step_collectRowOffset_nil
    (contents : OuterContents)
    (outerState : OuterState)
    (field : OffsetRowField)
    (innerState : inner.σ)
    (fieldReverse : List Bool) :
    machine.step
        (cfg
          (.inl (.collect (.offsetRow field)))
          outerState
          { contents with
            fieldReverse := fieldReverse }
          innerState
          (rowOffsetReturnInnerStacks [])) =
      some
        (cfg
          (.inl
            (.moveField
              (.appendRow
                (offsetRowTarget field))))
          initialOuterState
          { contents with
            fieldReverse := fieldReverse }
          inner.initialState emptyInnerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, collectStatement,
    storeRowOffsetOutput,
    emptyInnerStacks]
  rw [recordStacks_update_inner,
    emptyInnerStacks_update_empty]
  simp [resetControls]
  rfl

/-! ## Exact intermediate-row collection -/

/-- Collect an arbitrary encoded offset-row result into the reverse work
stack. -/
def collectRowOffset_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (field : OffsetRowField)
    (innerState : inner.σ)
    (bits fieldReverse : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl (.collect (.offsetRow field)))
        outerState
        { contents with
          fieldReverse := fieldReverse }
        innerState
        (rowOffsetReturnInnerStacks bits))
      (some
        (cfg
          (.inl
            (.moveField
              (.appendRow
                (offsetRowTarget field))))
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
          (step_collectRowOffset_nil
            contents outerState field innerState
            fieldReverse))
  | cons bit bits induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_collectRowOffset_cons
            contents outerState field innerState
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

/-- Dispatch and collect the semantic result of one genuine row-offset
call. -/
def dispatchCollectRowOffset_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (field : OffsetRowField)
    (innerState : inner.σ)
    (offset : List Bool)
    (row : List (List Bool))
    (fieldReverse : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .returnDispatch)
        { outerState with
          action := .offsetRow field }
        { contents with
          fieldReverse := fieldReverse }
        innerState
        (rowOffsetReturned (offset, row)).stk)
      (some
        (cfg
          (.inl
            (.moveField
              (.appendRow
                (offsetRowTarget field))))
          initialOuterState
          { contents with
            fieldReverse :=
              (RecordWords.rowEncoding.encode
                (TM2BinaryAdditionRow.addOffsetWords
                  (offset, row))).reverse ++
                fieldReverse }
          inner.initialState emptyInnerStacks))
      ((RecordWords.rowEncoding.encode
          (TM2BinaryAdditionRow.addOffsetWords
            (offset, row))).length + 2) := by
  have dispatch :=
    evalsToInTime_one machine.step
      (step_returnDispatch
        { contents with
          fieldReverse := fieldReverse }
        { outerState with
          action := .offsetRow field }
        innerState
        (rowOffsetReturned (offset, row)).stk)
  have collect :=
    collectRowOffset_evalsInTime
      contents
      { outerState with
        action := .offsetRow field }
      field innerState
      (rowOffsetResultBits (offset, row))
      fieldReverse
  simp only [rowOffsetReturned_stk] at dispatch collect
  have complete :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _ dispatch collect
  convert complete using 1
  all_goals simp [rowOffsetResultBits_pair]

end

end Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord
