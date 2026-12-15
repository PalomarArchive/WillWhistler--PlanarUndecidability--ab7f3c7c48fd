module

public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.ProductParse

/-!
# Exact first-record retention for the disjoint-union router

This module proves the three representation-level scans used after public
product parsing:

* a doubly framed singleton scalar is reduced to its raw reversed word;
* one fixed outer row frame is reduced to its complete reversed row
  encoding; and
* the remaining port-table tail is retained byte-for-byte in reverse.

No client is invoked and no semantic payload is decoded.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord

open Turing
open Undec.Core.Holant.Complexity.TM2Run

noncomputable section

/-! ## Singleton scalar payload -/

/-- Caller state after sequentially retaining a list of raw payload bits. -/
def afterScalarPayload :
    OuterState → List Bool → OuterState
  | state, [] => state
  | state, bit :: bits =>
      afterScalarPayload
        { state with buffer := some bit } bits

@[simp]
theorem afterScalarPayload_action
    (state : OuterState)
    (bits : List Bool) :
    (afterScalarPayload state bits).action =
      state.action := by
  induction bits generalizing state with
  | nil =>
      rfl
  | cons bit bits induction =>
      simpa [afterScalarPayload] using
        induction
          { state with buffer := some bit }

/-- Scan and retain every raw bit of one first-record singleton field.
Exactly two outer tokens are consumed per raw bit. -/
def scanFirstScalarPayload_evalsInTime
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
        (.inl (.readFirstScalar field .token))
        outerState
        { contents with
          firstComponent :=
            framedListPayload
                (framedListPayload bits) ++ input
          firstScalar :=
            Function.update contents.firstScalar
              field stored }
        innerState innerStacks)
      (some
        (cfg
          (.inl (.readFirstScalar field .token))
          (afterScalarPayload outerState bits)
          { contents with
            firstComponent := input
            firstScalar :=
              Function.update contents.firstScalar
                field (bits.reverse ++ stored) }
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
                (.readFirstScalar field .token))
              outerState
              { contents with
                firstComponent :=
                  framedListPayload
                      (framedListPayload
                        (bit :: bits)) ++ input
                firstScalar :=
                  Function.update
                    contents.firstScalar field stored }
              innerState innerStacks)
            (some
              (cfg
                (.inl
                  (.readFirstScalar
                    field .payload))
                { outerState with buffer := some false }
                { contents with
                  firstComponent :=
                    false :: bit ::
                      framedListPayload
                        (framedListPayload bits) ++
                          input
                  firstScalar :=
                    Function.update
                      contents.firstScalar field stored }
                innerState innerStacks))
            1 :=
        evalsToInTime_one machine.step
          (by
            simpa [framedListPayload,
              List.append_assoc] using
              (step_firstScalar_token_payload
                { contents with
                  firstScalar :=
                    Function.update
                      contents.firstScalar field stored }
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
                (.readFirstScalar field .payload))
              { outerState with buffer := some false }
              { contents with
                firstComponent :=
                  false :: bit ::
                    framedListPayload
                      (framedListPayload bits) ++ input
                firstScalar :=
                  Function.update
                    contents.firstScalar field stored }
              innerState innerStacks)
            (some
              (cfg
                (.inl
                  (.readFirstScalar field .token))
                { outerState with buffer := some bit }
                { contents with
                  firstComponent :=
                    framedListPayload
                        (framedListPayload bits) ++
                      input
                  firstScalar :=
                    Function.update
                      contents.firstScalar field
                      (bit :: stored) }
                innerState innerStacks))
            1 :=
        evalsToInTime_one machine.step
          (by
            simpa using
              (step_firstScalar_payload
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

/-! ## Singleton fixed controls -/

/-- Consume the inner separator, inner finish, and outer field separator
after one first-record scalar payload. -/
def firstScalarControl_evalsInTime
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
        (.inl (.readFirstScalar field .token))
        outerState
        { contents with
          firstComponent :=
            singletonControlSuffix ++ input }
        innerState innerStacks)
      (some
        (cfg (.inl (afterFirstScalar field))
          { outerState with buffer := some false }
          { contents with firstComponent := input }
          innerState innerStacks))
      5 := by
  have first :=
    evalsToInTime_one machine.step
      (step_firstScalar_token_control
        contents outerState field
        ([false, false, false, true,
            false, true, true, false] ++ input)
        innerState innerStacks)
  have second :=
    evalsToInTime_one machine.step
      (step_firstScalar_control_separator
        contents
        { outerState with buffer := some true }
        field
        ([false, true, false, true,
            true, false] ++ input)
        innerState innerStacks)
  have third :=
    evalsToInTime_one machine.step
      (step_firstScalar_token_control
        contents
        { outerState with buffer := some false }
        field
        ([false, true, true, false] ++ input)
        innerState innerStacks)
  have fourth :=
    evalsToInTime_one machine.step
      (step_firstScalar_control_finish
        contents
        { outerState with buffer := some true }
        field ([true, false] ++ input)
        innerState innerStacks)
  have fifth :=
    evalsToInTime_one machine.step
      (step_firstScalar_outer_separator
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

/-- Complete exact scan of one canonical singleton first-record field. -/
def firstScalarField_evalsInTime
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
        (.inl (.readFirstScalar field .token))
        outerState
        { contents with
          firstComponent :=
            RecordWords.fieldFrame [bits] ++ input
          firstScalar :=
            Function.update contents.firstScalar
              field stored }
        innerState innerStacks)
      (some
        (cfg (.inl (afterFirstScalar field))
          { outerState with buffer := some false }
          { contents with
            firstComponent := input
            firstScalar :=
              Function.update contents.firstScalar
                field (bits.reverse ++ stored) }
          innerState innerStacks))
      (2 * bits.length + 5) := by
  have payload :=
    scanFirstScalarPayload_evalsInTime
      contents outerState field bits
      (singletonControlSuffix ++ input)
      stored innerState innerStacks
  have controls :=
    firstScalarControl_evalsInTime
      { contents with
        firstScalar :=
          Function.update contents.firstScalar
            field (bits.reverse ++ stored) }
      (afterScalarPayload outerState bits)
      field input innerState innerStacks
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step (2 * bits.length) 5
      _ _ _ payload controls
  rw [show
    RecordWords.fieldFrame [bits] =
      framedListPayload (framedListPayload bits) ++
        singletonControlSuffix from
    TM2BinaryShapeRecord.RecordWords.singletonFieldFrame_eq
      bits]
  simpa [List.append_assoc, Nat.add_comm] using complete

/-! ## Fixed row fields -/

/-- Unframe one first-record row into complete reversed row-encoding bits. -/
def firstRow_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (field : RowField)
    (bits input stored : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl (.readFirstRow field))
        outerState
        { contents with
          firstComponent :=
            (framedListPayload bits ++
              [true, false]) ++ input
          firstList :=
            Function.update contents.firstList
              (.row field) stored }
        innerState innerStacks)
      (some
        (cfg (.inl (afterFirstRow field))
          { outerState with buffer := some false }
          { contents with
            firstComponent := input
            firstList :=
              Function.update contents.firstList
                (.row field)
                (bits.reverse ++ stored) }
          innerState innerStacks))
      (bits.length + 1) := by
  induction bits generalizing
      outerState stored with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_firstRow_separator
            { contents with
              firstList :=
                Function.update contents.firstList
                  (.row field) stored }
            outerState field input innerState innerStacks))
  | cons bit bits induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg (.inl (.readFirstRow field))
              outerState
              { contents with
                firstComponent :=
                  (framedListPayload
                      (bit :: bits) ++
                    [true, false]) ++ input
                firstList :=
                  Function.update contents.firstList
                    (.row field) stored }
              innerState innerStacks)
            (some
              (cfg (.inl (.readFirstRow field))
                { outerState with buffer := some bit }
                { contents with
                  firstComponent :=
                    (framedListPayload bits ++
                      [true, false]) ++ input
                  firstList :=
                    Function.update contents.firstList
                      (.row field) (bit :: stored) }
                innerState innerStacks))
            1 :=
        evalsToInTime_one machine.step
          (step_firstRow_payload
            contents outerState field bit
            ((framedListPayload bits ++
                [true, false]) ++ input)
            stored innerState innerStacks)
      have tailRun :=
        induction
          { outerState with buffer := some bit }
          (bit :: stored)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (bits.length + 1)
          _ _ _ firstStep tailRun
      simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using complete

/-- Canonical-row specialisation of the opaque first-row scan. -/
def firstCanonicalRow_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (field : RowField)
    (row : List (List Bool))
    (input stored : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl (.readFirstRow field))
        outerState
        { contents with
          firstComponent :=
            RecordWords.fieldFrame row ++ input
          firstList :=
            Function.update contents.firstList
              (.row field) stored }
        innerState innerStacks)
      (some
        (cfg (.inl (afterFirstRow field))
          { outerState with buffer := some false }
          { contents with
            firstComponent := input
            firstList :=
              Function.update contents.firstList
                (.row field)
                ((RecordWords.rowEncoding.encode row).reverse
                  ++ stored) }
          innerState innerStacks))
      (RecordWords.rowEncoding.size row + 1) := by
  simpa [RecordWords.fieldFrame,
    framedListElement, BitEncoding.size] using
    firstRow_evalsInTime
      contents outerState field
      (RecordWords.rowEncoding.encode row)
      input stored innerState innerStacks

/-! ## Variable port tail -/

/-- Retain a complete first-record port-table word byte-for-byte. -/
def firstPort_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (bits stored : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .readFirstPort)
        outerState
        { contents with
          firstComponent := bits
          firstList :=
            Function.update contents.firstList
              .portFlag stored }
        innerState innerStacks)
      (some
        (cfg
          (.inl
            (.readSecondScalar .flagCount .token))
          { outerState with buffer := none }
          { contents with
            firstComponent := []
            firstList :=
              Function.update contents.firstList
                .portFlag
                (bits.reverse ++ stored) }
          innerState innerStacks))
      (bits.length + 1) := by
  induction bits generalizing
      outerState stored with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_firstPort_nil
            { contents with
              firstList :=
                Function.update contents.firstList
                  .portFlag stored }
            outerState innerState innerStacks))
  | cons bit bits induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg (.inl .readFirstPort)
              outerState
              { contents with
                firstComponent := bit :: bits
                firstList :=
                  Function.update contents.firstList
                    .portFlag stored }
              innerState innerStacks)
            (some
              (cfg (.inl .readFirstPort)
                { outerState with buffer := some bit }
                { contents with
                  firstComponent := bits
                  firstList :=
                    Function.update contents.firstList
                      .portFlag (bit :: stored) }
                innerState innerStacks))
            1 :=
        evalsToInTime_one machine.step
          (step_firstPort_cons contents outerState
            bit bits stored innerState innerStacks)
      have tailRun :=
        induction
          { outerState with buffer := some bit }
          (bit :: stored)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (bits.length + 1)
          _ _ _ firstStep tailRun
      simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using complete

end

end Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord
