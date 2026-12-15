module

public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.Calls

/-!
# Second-record scalar parsing for disjoint union

This module proves the exact representation-level scan from one canonical
second-record singleton field to the corresponding scalar-addition
preparation phase. It retains the arbitrary raw word in reverse and leaves
all first-record storage unchanged.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord

open Turing
open Undec.Core.Holant.Complexity.TM2Run

noncomputable section

local instance secondScalarInnerKDecidableEq :
    DecidableEq inner.K :=
  inner.kDecidableEq

/-- Scan every raw bit of one second-record singleton field. -/
def scanSecondScalarPayload_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (field : ScalarField)
    (bits input stored : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl (.readSecondScalar field .token))
        outerState
        { contents with
          input :=
            framedListPayload
                (framedListPayload bits) ++ input
          fieldReverse := stored }
        innerState innerStacks)
      (some
        (cfg
          (.inl (.readSecondScalar field .token))
          (afterScalarPayload outerState bits)
          { contents with
            input := input
            fieldReverse := bits.reverse ++ stored }
          innerState innerStacks))
      (2 * bits.length) := by
  induction bits generalizing
      outerState stored with
  | nil =>
      exact
        { steps := 0
          evals_in_steps := rfl
          steps_le_m := le_rfl }
  | cons bit bits induction =>
      have tokenStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg
              (.inl
                (.readSecondScalar field .token))
              outerState
              { contents with
                input :=
                  framedListPayload
                      (framedListPayload
                        (bit :: bits)) ++ input
                fieldReverse := stored }
              innerState innerStacks)
            (some
              (cfg
                (.inl
                  (.readSecondScalar
                    field .payload))
                { outerState with buffer := some false }
                { contents with
                  input :=
                    false :: bit ::
                      framedListPayload
                        (framedListPayload bits) ++
                          input
                  fieldReverse := stored }
                innerState innerStacks))
            1 :=
        evalsToInTime_one machine.step
          (by
            simpa [framedListPayload,
              List.append_assoc] using
              (step_secondScalar_token_payload
                { contents with fieldReverse := stored }
                outerState field
                (false :: bit ::
                  framedListPayload
                    (framedListPayload bits) ++ input)
                innerState innerStacks))
      have payloadStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg
              (.inl
                (.readSecondScalar field .payload))
              { outerState with buffer := some false }
              { contents with
                input :=
                  false :: bit ::
                    framedListPayload
                      (framedListPayload bits) ++ input
                fieldReverse := stored }
              innerState innerStacks)
            (some
              (cfg
                (.inl
                  (.readSecondScalar field .token))
                { outerState with buffer := some bit }
                { contents with
                  input :=
                    framedListPayload
                        (framedListPayload bits) ++
                      input
                  fieldReverse := bit :: stored }
                innerState innerStacks))
            1 :=
        evalsToInTime_one machine.step
          (by
            simpa using
              (step_secondScalar_payload
                contents
                { outerState with buffer := some false }
                field bit
                (framedListPayload
                    (framedListPayload bits) ++ input)
                stored innerState innerStacks))
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1 _ _ _
          tokenStep payloadStep
      have tailRun :=
        induction
          { outerState with buffer := some bit }
          (bit :: stored)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 2 (2 * bits.length)
          _ _ _ firstTwo tailRun
      simpa [afterScalarPayload, List.reverse_cons, List.append_assoc,
        Nat.mul_add, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using complete

/-- Consume the fixed nested controls and outer separator after one second
scalar payload. -/
def secondScalarControl_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (field : ScalarField)
    (input : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl (.readSecondScalar field .token))
        outerState
        { contents with
          input := singletonControlSuffix ++ input }
        innerState innerStacks)
      (some
        (cfg
          (.inl (.moveField (.sum field)))
          { outerState with buffer := some false }
          { contents with input := input }
          innerState innerStacks))
      5 := by
  have first :=
    evalsToInTime_one machine.step
      (step_secondScalar_token_control
        contents outerState field
        ([false, false, false, true,
            false, true, true, false] ++ input)
        innerState innerStacks)
  have second :=
    evalsToInTime_one machine.step
      (step_secondScalar_control_separator
        contents
        { outerState with buffer := some true }
        field
        ([false, true, false, true,
            true, false] ++ input)
        innerState innerStacks)
  have third :=
    evalsToInTime_one machine.step
      (step_secondScalar_token_control
        contents
        { outerState with buffer := some false }
        field
        ([false, true, true, false] ++ input)
        innerState innerStacks)
  have fourth :=
    evalsToInTime_one machine.step
      (step_secondScalar_control_finish
        contents
        { outerState with buffer := some true }
        field ([true, false] ++ input)
        innerState innerStacks)
  have fifth :=
    evalsToInTime_one machine.step
      (step_secondScalar_outer_separator
        contents
        { outerState with buffer := some true }
        field input innerState innerStacks)
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step 1 1 _ _ _ first second
  have firstThree :=
    StateTransition.EvalsToInTime.trans
      machine.step 2 1 _ _ _ firstTwo third
  have firstFour :=
    StateTransition.EvalsToInTime.trans
      machine.step 3 1 _ _ _ firstThree fourth
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step 4 1 _ _ _ firstFour fifth
  simpa [singletonControlSuffix,
    TM2BinaryShapeRecord.RecordWords.singletonControlSuffix,
    framedListPayload] using complete

/-- Complete exact scan of one canonical second-record scalar field. -/
def secondScalarField_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (field : ScalarField)
    (bits input stored : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl (.readSecondScalar field .token))
        outerState
        { contents with
          input := RecordWords.fieldFrame [bits] ++ input
          fieldReverse := stored }
        innerState innerStacks)
      (some
        (cfg
          (.inl (.moveField (.sum field)))
          { outerState with buffer := some false }
          { contents with
            input := input
            fieldReverse := bits.reverse ++ stored }
          innerState innerStacks))
      (2 * bits.length + 5) := by
  have payload :=
    scanSecondScalarPayload_evalsInTime
      contents outerState field bits
      (singletonControlSuffix ++ input)
      stored innerState innerStacks
  have controls :=
    secondScalarControl_evalsInTime
      { contents with
        fieldReverse := bits.reverse ++ stored }
      (afterScalarPayload outerState bits)
      field input innerState innerStacks
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step (2 * bits.length) 5
      _ _ _ payload
      controls
  rw [show
    RecordWords.fieldFrame [bits] =
      framedListPayload (framedListPayload bits) ++
        singletonControlSuffix from
    TM2BinaryShapeRecord.RecordWords.singletonFieldFrame_eq
      bits]
  simpa [List.append_assoc, Nat.add_comm] using complete

/-! ## Scalar-client input preparation -/

/-- Restore a reversed second scalar onto the selected client input. -/
def moveScalar_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (field : ScalarField)
    (stored accumulated : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl (.moveField (.sum field)))
        outerState
        { contents with fieldReverse := stored }
        inner.initialState
        (scalarInitInnerStacks accumulated))
      (some
        (cfg
          (.inl (.beginSimplePrefix (.sum field)))
          { buffer := none, action := .sum field }
          { contents with fieldReverse := [] }
          inner.initialState
          (scalarInitInnerStacks
            (stored.reverse ++ accumulated))))
      (stored.length + 1) := by
  induction stored generalizing outerState
      accumulated with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_moveScalar_nil contents outerState
            field inner.initialState
            (scalarInitInnerStacks accumulated)))
  | cons bit stored induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_moveScalar_cons contents outerState
            field bit stored inner.initialState
            (scalarInitInnerStacks accumulated)
            (scalarInputSymbols accumulated))
      rw [scalarInitInnerStacks_update
        accumulated accumulated] at firstStep
      rw [scalarInitInnerStacks_push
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

/-- Push the self-delimiting product separator above the restored second
scalar. -/
def beginScalarPrefix_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (field : ScalarField)
    (accumulated : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl (.beginSimplePrefix (.sum field)))
        outerState contents inner.initialState
        (scalarInitInnerStacks accumulated))
      (some
        (cfg
          (.inl (.buildSimplePrefix (.sum field)))
          outerState contents inner.initialState
          (scalarInitInnerStacks
            (true :: accumulated))))
      1 := by
  have step :=
    evalsToInTime_one machine.step
      (step_beginScalarPrefix contents outerState
        field inner.initialState
        (scalarInitInnerStacks accumulated)
        (scalarInputSymbols accumulated))
  rw [scalarInitInnerStacks_update
    accumulated accumulated] at step
  rw [scalarInitInnerStacks_push
    true accumulated] at step
  exact step

/-- Copy one retained reversed first scalar into the doubled first product
frame while retaining a restoration copy. -/
def buildScalarPrefix_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (field : ScalarField)
    (stored scratch accumulated : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl (.buildSimplePrefix (.sum field)))
        outerState
        { contents with
          firstScalar :=
            Function.update contents.firstScalar
              field stored
          retainScratch := scratch }
        inner.initialState
        (scalarInitInnerStacks accumulated))
      (some
        (cfg
          (.inl (.restoreSimplePrefix (.sum field)))
          { outerState with buffer := none }
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                field []
            retainScratch :=
              stored.reverse ++ scratch }
          inner.initialState
          (scalarInitInnerStacks
            (framedListPayload stored.reverse ++
              accumulated))))
      (stored.length + 1) := by
  induction stored generalizing outerState
      scratch accumulated with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_buildScalarPrefix_nil contents
            outerState field scratch
            inner.initialState
            (scalarInitInnerStacks accumulated)))
  | cons bit stored induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_buildScalarPrefix_cons contents
            outerState field bit stored scratch
            inner.initialState
            (scalarInitInnerStacks accumulated)
            (scalarInputSymbols accumulated))
      rw [scalarInitInnerStacks_update
        accumulated accumulated] at firstStep
      rw [scalarInitInnerStacks_push_two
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

/-- Restore the retained first scalar and enter the scalar client's genuine
main label. -/
def restoreScalarPrefix_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (field : ScalarField)
    (stored restored accumulated : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl (.restoreSimplePrefix (.sum field)))
        outerState
        { contents with
          firstScalar :=
            Function.update contents.firstScalar
              field restored
          retainScratch := stored }
        inner.initialState
        (scalarInitInnerStacks accumulated))
      (some
        (cfg (.inr scalarMainLabel)
          { outerState with buffer := none }
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                field (stored.reverse ++ restored)
            retainScratch := [] }
          inner.initialState
          (scalarInitInnerStacks accumulated)))
      (stored.length + 1) := by
  induction stored generalizing outerState
      restored with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_restoreScalarPrefix_nil
            { contents with
              firstScalar :=
                Function.update contents.firstScalar
                  field restored }
            outerState field inner.initialState
            (scalarInitInnerStacks accumulated)))
  | cons bit stored induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_restoreScalarPrefix_cons contents
            outerState field bit stored restored
            inner.initialState
            (scalarInitInnerStacks accumulated))
      have tailRun :=
        induction
          { outerState with buffer := some bit }
          (bit :: restored)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          _ _ _ firstStep tailRun
      simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using complete

/-- Complete scalar-call preparation. The retained first scalar is restored
byte-for-byte, all caller scratch is empty, and the inner stack family is
literally the selected scalar client's standard product input. -/
def prepareScalar_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (field : ScalarField)
    (first second : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl (.moveField (.sum field)))
        outerState
        { contents with
          firstScalar :=
            Function.update contents.firstScalar
              field first.reverse
          retainScratch := []
          fieldReverse := second.reverse }
        inner.initialState emptyInnerStacks)
      (some
        (cfg (.inr scalarMainLabel)
          { buffer := none, action := .sum field }
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                field first.reverse
            retainScratch := []
            fieldReverse := [] }
          inner.initialState
          (scalarEntry (first, second)).stk))
      (second.length + 2 * first.length + 4) := by
  have move :=
    moveScalar_evalsInTime
      { contents with
        firstScalar :=
          Function.update contents.firstScalar
            field first.reverse
        retainScratch := [] }
      outerState field second.reverse []
  have delimiter :=
    beginScalarPrefix_evalsInTime
      { contents with
        firstScalar :=
          Function.update contents.firstScalar
            field first.reverse
        retainScratch := []
        fieldReverse := [] }
      { buffer := none, action := .sum field }
      field second
  have build :=
    buildScalarPrefix_evalsInTime
      { contents with fieldReverse := [] }
      { buffer := none, action := .sum field }
      field first.reverse [] (true :: second)
  have restore :=
    restoreScalarPrefix_evalsInTime
      { contents with fieldReverse := [] }
      { buffer := none, action := .sum field }
      field first []
      (framedListPayload first ++ true :: second)
  simp only [List.reverse_reverse, List.append_nil] at move build restore
  have firstTwo :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      move
      delimiter
  have firstThree :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      firstTwo
      build
  have complete :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      firstThree
      restore
  convert complete using 1
  all_goals simp [
    TM2RetainedWordRow.productFirstFrame_eq_payload_append,
    List.append_assoc]
  omega

end

end Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord
