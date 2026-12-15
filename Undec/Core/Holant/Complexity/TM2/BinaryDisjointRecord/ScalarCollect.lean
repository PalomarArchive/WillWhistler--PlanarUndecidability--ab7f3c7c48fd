module

public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.SecondScalar

/-!
# Scalar result collection for disjoint union

This module closes one complete selected-client round trip.  It proves the
return dispatch step, pops the scalar leaf's translated output word, wraps
those raw bits in the exact canonical singleton-field frame, clears the
complete six-client stack family, and advances to the next record field.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord

open Turing
open Undec.Core.Holant.Complexity.TM2Run

noncomputable section

local instance scalarCollectInnerKDecidableEq :
    DecidableEq inner.K :=
  inner.kDecidableEq

/-! ## Singleton-frame representation -/

/-- The singleton field containing an empty raw word is precisely the
fixed control suffix. -/
theorem emptyScalarFieldFrame_eq :
    RecordWords.fieldFrame [[]] =
      singletonControlSuffix := by
  change
    TM2BinaryShapeRecord.RecordWords.fieldFrame [[]] =
      TM2BinaryShapeRecord.RecordWords.singletonControlSuffix
  rw [
    TM2BinaryShapeRecord.RecordWords.singletonFieldFrame_eq]
  rfl

/-- Prepending one raw bit prepends its two-level physical payload token to
the singleton field word. -/
theorem scalarFieldFrame_cons
    (bit : Bool) (bits : List Bool) :
    RecordWords.fieldFrame [bit :: bits] =
      [false, false, false, bit] ++
        RecordWords.fieldFrame [bits] := by
  change
    TM2BinaryShapeRecord.RecordWords.fieldFrame
        [bit :: bits] =
      [false, false, false, bit] ++
        TM2BinaryShapeRecord.RecordWords.fieldFrame [bits]
  rw [
    TM2BinaryShapeRecord.RecordWords.singletonFieldFrame_eq,
    TM2BinaryShapeRecord.RecordWords.singletonFieldFrame_eq]
  simp [framedListPayload]

/-! ## Local collection transitions -/

/-- Pop one translated scalar result bit and prepend its complete reversed
two-level payload token to the output accumulator. -/
theorem step_collectScalar_cons
    (contents : OuterContents)
    (outerState : OuterState)
    (field : ScalarField)
    (innerState : inner.σ)
    (bit : Bool) (bits outputReverse : List Bool) :
    machine.step
        (cfg (.inl (.collect (.sum field)))
          outerState
          { contents with
            outputReverse := outputReverse }
          innerState
          (scalarReturnInnerStacks
            (bit :: bits))) =
      some
        (cfg (.inl (.collect (.sum field)))
          { outerState with buffer := some bit }
          { contents with
            outputReverse :=
              bit :: false :: false :: false ::
                outputReverse }
          innerState
          (scalarReturnInnerStacks bits)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, collectStatement,
    storeScalarOutput, pushOutputBits]
  rw [recordStacks_update_inner,
    scalarReturnInnerStacks_pop]
  repeat rw [recordStacks_update_outer]
  simp [OuterContents.set]
  rfl

/-- Exhausting the scalar result adds the fixed singleton controls, resets
both finite controls, and advances to the next field. -/
theorem step_collectScalar_nil
    (contents : OuterContents)
    (outerState : OuterState)
    (field : ScalarField)
    (innerState : inner.σ)
    (outputReverse : List Bool) :
    machine.step
        (cfg (.inl (.collect (.sum field)))
          outerState
          { contents with
            outputReverse := outputReverse }
          innerState
          (scalarReturnInnerStacks [])) =
      some
        (cfg (.inl (afterScalarCollect field))
          initialOuterState
          { contents with
            outputReverse :=
              singletonControlSuffix.reverse ++
                outputReverse }
          inner.initialState emptyInnerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, collectStatement,
    storeScalarOutput, pushOutputBits,
    emptyInnerStacks,
    singletonControlSuffix,
    TM2BinaryShapeRecord.RecordWords.singletonControlSuffix]
  rw [recordStacks_update_inner,
    emptyInnerStacks_update_empty]
  repeat rw [recordStacks_update_outer]
  simp [OuterContents.set]
  rfl

/-! ## Exact scalar result run -/

/-- Collect an arbitrary scalar result word into its literal canonical
singleton field. -/
def collectScalar_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (field : ScalarField)
    (innerState : inner.σ)
    (bits outputReverse : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl (.collect (.sum field)))
        outerState
        { contents with
          outputReverse := outputReverse }
        innerState
        (scalarReturnInnerStacks bits))
      (some
        (cfg (.inl (afterScalarCollect field))
          initialOuterState
          { contents with
            outputReverse :=
              (RecordWords.fieldFrame [bits]).reverse ++
                outputReverse }
          inner.initialState emptyInnerStacks))
      (bits.length + 1) := by
  induction bits generalizing outerState
      outputReverse with
  | nil =>
      rw [emptyScalarFieldFrame_eq]
      simpa using
        (evalsToInTime_one machine.step
          (step_collectScalar_nil contents
            outerState field innerState
            outputReverse))
  | cons bit bits induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_collectScalar_cons contents
            outerState field innerState bit bits
            outputReverse)
      have tailRun :=
        induction
          { outerState with buffer := some bit }
          (bit :: false :: false :: false ::
            outputReverse)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (bits.length + 1)
          _ _ _ firstStep tailRun
      rw [scalarFieldFrame_cons]
      simpa [List.reverse_append,
        List.append_assoc, Nat.add_assoc] using complete

/-- Dispatch and collect a scalar result returned by the nested client. -/
def dispatchCollectScalar_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (field : ScalarField)
    (innerState : inner.σ)
    (bits outputReverse : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .returnDispatch)
        { outerState with action := .sum field }
        { contents with
          outputReverse := outputReverse }
        innerState
        (scalarReturnInnerStacks bits))
      (some
        (cfg (.inl (afterScalarCollect field))
          initialOuterState
          { contents with
            outputReverse :=
              (RecordWords.fieldFrame [bits]).reverse ++
                outputReverse }
          inner.initialState emptyInnerStacks))
      (bits.length + 2) := by
  have dispatch :=
    evalsToInTime_one machine.step
      (step_returnDispatch
        { contents with
          outputReverse := outputReverse }
        { outerState with action := .sum field }
        innerState
        (scalarReturnInnerStacks bits))
  have collect :=
    collectScalar_evalsInTime contents
      { outerState with action := .sum field }
      field innerState bits outputReverse
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step 1 (bits.length + 1)
      _ _ _ dispatch collect
  simpa [Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

end

end Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord
