module

public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.TableOffsetPrepare

/-!
# Port-table-offset result collection

The nested table-offset client returns one complete encoded table.  It is
collected into reverse caller storage and routed to the table-append phase.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord

open Turing
open Undec.Core.Holant.Complexity.TM2Run

noncomputable section

local instance tableOffsetCollectInnerKDecidableEq :
    DecidableEq inner.K :=
  inner.kDecidableEq

theorem step_collectTableOffset_cons
    (contents : OuterContents)
    (outerState : OuterState)
    (innerState : inner.σ)
    (bit : Bool)
    (bits fieldReverse : List Bool) :
    machine.step
        (cfg (.inl (.collect .offsetTable))
          outerState
          { contents with
            fieldReverse := fieldReverse }
          innerState
          (tableOffsetReturnInnerStacks
            (bit :: bits))) =
      some
        (cfg (.inl (.collect .offsetTable))
          { outerState with buffer := some bit }
          { contents with
            fieldReverse := bit :: fieldReverse }
          innerState
          (tableOffsetReturnInnerStacks bits)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, collectStatement,
    storeTableOffsetOutput]
  rw [recordStacks_update_inner,
    tableOffsetReturnInnerStacks_pop]
  rw [recordStacks_update_outer]
  simp [OuterContents.set]
  rfl

theorem step_collectTableOffset_nil
    (contents : OuterContents)
    (outerState : OuterState)
    (innerState : inner.σ)
    (fieldReverse : List Bool) :
    machine.step
        (cfg (.inl (.collect .offsetTable))
          outerState
          { contents with
            fieldReverse := fieldReverse }
          innerState
          (tableOffsetReturnInnerStacks [])) =
      some
        (cfg
          (.inl (.moveField .appendTable))
          initialOuterState
          { contents with
            fieldReverse := fieldReverse }
          inner.initialState emptyInnerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, collectStatement,
    storeTableOffsetOutput,
    emptyInnerStacks]
  rw [recordStacks_update_inner,
    emptyInnerStacks_update_empty]
  simp [resetControls]
  rfl

def collectTableOffset_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (innerState : inner.σ)
    (bits fieldReverse : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl (.collect .offsetTable))
        outerState
        { contents with
          fieldReverse := fieldReverse }
        innerState
        (tableOffsetReturnInnerStacks bits))
      (some
        (cfg
          (.inl (.moveField .appendTable))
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
          (step_collectTableOffset_nil
            contents outerState innerState
            fieldReverse))
  | cons bit bits induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_collectTableOffset_cons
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

def dispatchCollectTableOffset_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (innerState : inner.σ)
    (offset : List Bool)
    (table : List (List (List Bool)))
    (fieldReverse : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .returnDispatch)
        { outerState with action := .offsetTable }
        { contents with
          fieldReverse := fieldReverse }
        innerState
        (tableOffsetReturned (offset, table)).stk)
      (some
        (cfg
          (.inl (.moveField .appendTable))
          initialOuterState
          { contents with
            fieldReverse :=
              ((listBitEncoding
                RecordWords.rowEncoding).encode
                  (TM2BinaryAdditionTable.addOffsetTableWords
                    (offset, table))).reverse ++
                fieldReverse }
          inner.initialState emptyInnerStacks))
      (((listBitEncoding
          RecordWords.rowEncoding).encode
            (TM2BinaryAdditionTable.addOffsetTableWords
              (offset, table))).length + 2) := by
  have dispatch :=
    evalsToInTime_one machine.step
      (step_returnDispatch
        { contents with
          fieldReverse := fieldReverse }
        { outerState with action := .offsetTable }
        innerState
        (tableOffsetReturned (offset, table)).stk)
  have collect :=
    collectTableOffset_evalsInTime
      contents
      { outerState with action := .offsetTable }
      innerState
      (tableOffsetResultBits (offset, table))
      fieldReverse
  simp only [tableOffsetReturned_stk] at dispatch collect
  have complete :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _ dispatch collect
  convert complete using 1
  all_goals simp [tableOffsetResultBits_pair]

end

end Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord
