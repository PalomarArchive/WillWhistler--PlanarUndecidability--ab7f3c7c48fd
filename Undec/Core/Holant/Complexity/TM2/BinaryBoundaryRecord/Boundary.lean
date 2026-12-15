module

public import Undec.Core.Holant.Complexity.TM2.BinaryBoundaryRecord.Local

/-!
# Singleton boundary-count field scan

The boundary-count row is copied byte-for-byte while its sole raw word is
retained in reverse stack order.  This module audits that specialised
parser independently of unchanged fields and of either transformed-row
subroutine.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryBoundaryRecord

open Turing
open Undec.Core.Holant.Complexity.TM2Run

noncomputable section

/-! ## Local parser transitions -/

/-- An outer payload carrying the inner token bit `0` starts one boundary
payload bit. -/
theorem step_boundary_token_payload
    (outerState : OuterState)
    (input boundaryReverse boundaryScratch
      fieldReverse outputReverse output :
      List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg (.inl (.boundaryField .token))
          outerState (false :: false :: input)
          boundaryReverse boundaryScratch
          fieldReverse outputReverse output
          innerState innerStacks) =
      some
        (cfg (.inl (.boundaryField .payload))
          { outerState with buffer := some false }
          input boundaryReverse boundaryScratch
          fieldReverse
          (false :: false :: outputReverse)
          output innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, boundaryFieldStatement,
    afterBoundaryBit, storeOuter, recordStacks]
  rw [recordStacks_update_input,
    recordStacks_update_outputReverse,
    recordStacks_update_input,
    recordStacks_update_outputReverse]
  rfl

/-- The next outer payload supplies and retains the boundary-word bit. -/
theorem step_boundary_payload
    (outerState : OuterState)
    (bit : Bool)
    (input boundaryReverse boundaryScratch
      fieldReverse outputReverse output :
      List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg (.inl (.boundaryField .payload))
          outerState (false :: bit :: input)
          boundaryReverse boundaryScratch
          fieldReverse outputReverse output
          innerState innerStacks) =
      some
        (cfg (.inl (.boundaryField .token))
          { outerState with buffer := some bit }
          input (bit :: boundaryReverse)
          boundaryScratch fieldReverse
          (bit :: false :: outputReverse)
          output innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, boundaryFieldStatement,
    afterBoundaryBit, storeOuter, recordStacks]
  rw [recordStacks_update_input,
    recordStacks_update_outputReverse,
    recordStacks_update_input,
    recordStacks_update_outputReverse,
    recordStacks_update_boundaryReverse]
  rfl

/-- An outer payload carrying inner token bit `1` starts an inner control
token. -/
theorem step_boundary_token_control
    (outerState : OuterState)
    (input boundaryReverse boundaryScratch
      fieldReverse outputReverse output :
      List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg (.inl (.boundaryField .token))
          outerState (false :: true :: input)
          boundaryReverse boundaryScratch
          fieldReverse outputReverse output
          innerState innerStacks) =
      some
        (cfg (.inl (.boundaryField .control))
          { outerState with buffer := some true }
          input boundaryReverse boundaryScratch
          fieldReverse
          (true :: false :: outputReverse)
          output innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, boundaryFieldStatement,
    afterBoundaryBit, storeOuter, recordStacks]
  rw [recordStacks_update_input,
    recordStacks_update_outputReverse,
    recordStacks_update_input,
    recordStacks_update_outputReverse]
  rfl

/-- Inner separator `10` returns to payload-token scanning. -/
theorem step_boundary_control_separator
    (outerState : OuterState)
    (input boundaryReverse boundaryScratch
      fieldReverse outputReverse output :
      List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg (.inl (.boundaryField .control))
          outerState (false :: false :: input)
          boundaryReverse boundaryScratch
          fieldReverse outputReverse output
          innerState innerStacks) =
      some
        (cfg (.inl (.boundaryField .token))
          { outerState with buffer := some false }
          input boundaryReverse boundaryScratch
          fieldReverse
          (false :: false :: outputReverse)
          output innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, boundaryFieldStatement,
    afterBoundaryBit, storeOuter, recordStacks]
  rw [recordStacks_update_input,
    recordStacks_update_outputReverse,
    recordStacks_update_input,
    recordStacks_update_outputReverse]
  rfl

/-- Inner finish token `11` completes the singleton-row parser. -/
theorem step_boundary_control_finish
    (outerState : OuterState)
    (input boundaryReverse boundaryScratch
      fieldReverse outputReverse output :
      List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg (.inl (.boundaryField .control))
          outerState (false :: true :: input)
          boundaryReverse boundaryScratch
          fieldReverse outputReverse output
          innerState innerStacks) =
      some
        (cfg (.inl (.boundaryField .done))
          { outerState with buffer := some true }
          input boundaryReverse boundaryScratch
          fieldReverse
          (true :: false :: outputReverse)
          output innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, boundaryFieldStatement,
    afterBoundaryBit, storeOuter, recordStacks]
  rw [recordStacks_update_input,
    recordStacks_update_outputReverse,
    recordStacks_update_input,
    recordStacks_update_outputReverse]
  rfl

/-- The outer separator `10` is copied and advances to the circles field. -/
theorem step_boundary_outer_separator
    (outerState : OuterState)
    (input boundaryReverse boundaryScratch
      fieldReverse outputReverse output :
      List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg (.inl (.boundaryField .done))
          outerState (true :: false :: input)
          boundaryReverse boundaryScratch
          fieldReverse outputReverse output
          innerState innerStacks) =
      some
        (cfg (.inl (.copyField .circles))
          { outerState with buffer := some false }
          input boundaryReverse boundaryScratch
          fieldReverse
          (false :: true :: outputReverse)
          output innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, boundaryFieldStatement,
    storeOuter, recordStacks]
  rw [recordStacks_update_input,
    recordStacks_update_outputReverse,
    recordStacks_update_input,
    recordStacks_update_outputReverse]
  rfl

/-! ## Recursive boundary payload scan -/

/-- Finite caller state after retaining a sequence of boundary bits. -/
def afterBoundaryPayload :
    OuterState → List Bool → OuterState
  | state, [] => state
  | state, bit :: bits =>
      afterBoundaryPayload
        { state with buffer := some bit } bits

@[simp]
theorem afterBoundaryPayload_action
    (state : OuterState)
    (bits : List Bool) :
    (afterBoundaryPayload state bits).action =
      state.action := by
  induction bits generalizing state with
  | nil =>
      rfl
  | cons bit bits induction =>
      simpa [afterBoundaryPayload] using
        induction
          { state with buffer := some bit }

/-- Scan and retain all raw payload bits before the singleton row's fixed
control suffix.  Two outer tokens are consumed per retained bit. -/
def scanBoundaryPayload_evalsInTime
    (outerState : OuterState)
    (bits input boundaryReverse boundaryScratch
      fieldReverse outputReverse output :
      List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl (.boundaryField .token))
        outerState
        (framedListPayload
            (framedListPayload bits) ++ input)
        boundaryReverse boundaryScratch
        fieldReverse outputReverse output
        innerState innerStacks)
      (some
        (cfg (.inl (.boundaryField .token))
          (afterBoundaryPayload outerState bits)
          input
          (bits.reverse ++ boundaryReverse)
          boundaryScratch fieldReverse
          ((framedListPayload
              (framedListPayload bits)).reverse ++
            outputReverse)
          output innerState innerStacks))
      (2 * bits.length) := by
  induction bits generalizing outerState
      boundaryReverse outputReverse with
  | nil =>
      exact
        { steps := 0
          evals_in_steps := rfl
          steps_le_m := le_rfl }
  | cons bit bits induction =>
      have tokenStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg (.inl (.boundaryField .token))
              outerState
              (framedListPayload
                  (framedListPayload (bit :: bits)) ++
                input)
              boundaryReverse boundaryScratch
              fieldReverse outputReverse output
              innerState innerStacks)
            (some
              (cfg (.inl (.boundaryField .payload))
                { outerState with buffer := some false }
                (false :: bit ::
                  framedListPayload
                    (framedListPayload bits) ++ input)
                boundaryReverse boundaryScratch
                fieldReverse
                (false :: false :: outputReverse)
                output innerState innerStacks))
            1 :=
        evalsToInTime_one machine.step
          (by
            simpa [framedListPayload,
              List.append_assoc] using
              step_boundary_token_payload outerState
                (false :: bit ::
                  framedListPayload
                    (framedListPayload bits) ++ input)
                boundaryReverse boundaryScratch
                fieldReverse outputReverse output
                innerState innerStacks)
      have payloadStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg (.inl (.boundaryField .payload))
              { outerState with buffer := some false }
              (false :: bit ::
                framedListPayload
                  (framedListPayload bits) ++ input)
              boundaryReverse boundaryScratch
              fieldReverse
              (false :: false :: outputReverse)
              output innerState innerStacks)
            (some
              (cfg (.inl (.boundaryField .token))
                { outerState with buffer := some bit }
                (framedListPayload
                    (framedListPayload bits) ++ input)
                (bit :: boundaryReverse)
                boundaryScratch fieldReverse
                (bit :: false :: false :: false ::
                  outputReverse)
                output innerState innerStacks))
            1 :=
        evalsToInTime_one machine.step
          (by
            simpa using
              step_boundary_payload
                { outerState with buffer := some false }
                bit
                (framedListPayload
                  (framedListPayload bits) ++ input)
                boundaryReverse boundaryScratch
                fieldReverse
                (false :: false :: outputReverse)
                output innerState innerStacks)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg (.inl (.boundaryField .token))
            outerState
            (framedListPayload
                (framedListPayload (bit :: bits)) ++
              input)
            boundaryReverse boundaryScratch
            fieldReverse outputReverse output
            innerState innerStacks)
          (cfg (.inl (.boundaryField .payload))
            { outerState with buffer := some false }
            (false :: bit ::
              framedListPayload
                (framedListPayload bits) ++ input)
            boundaryReverse boundaryScratch
            fieldReverse
            (false :: false :: outputReverse)
            output innerState innerStacks)
          (some
            (cfg (.inl (.boundaryField .token))
              { outerState with buffer := some bit }
              (framedListPayload
                  (framedListPayload bits) ++ input)
              (bit :: boundaryReverse)
              boundaryScratch fieldReverse
              (bit :: false :: false :: false ::
                outputReverse)
              output innerState innerStacks))
          tokenStep payloadStep
      have tailRun :=
        induction
          { outerState with buffer := some bit }
          (bit :: boundaryReverse)
          (bit :: false :: false :: false ::
            outputReverse)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 2 (2 * bits.length)
          (cfg (.inl (.boundaryField .token))
            outerState
            (framedListPayload
                (framedListPayload (bit :: bits)) ++
              input)
            boundaryReverse boundaryScratch
            fieldReverse outputReverse output
            innerState innerStacks)
          (cfg (.inl (.boundaryField .token))
            { outerState with buffer := some bit }
            (framedListPayload
                (framedListPayload bits) ++ input)
            (bit :: boundaryReverse)
            boundaryScratch fieldReverse
            (bit :: false :: false :: false ::
              outputReverse)
            output innerState innerStacks)
          (some
            (cfg (.inl (.boundaryField .token))
              (afterBoundaryPayload outerState
                (bit :: bits))
              input
              ((bit :: bits).reverse ++
                boundaryReverse)
              boundaryScratch fieldReverse
              ((framedListPayload
                  (framedListPayload
                    (bit :: bits))).reverse ++
                outputReverse)
              output innerState innerStacks))
          (by simpa using firstTwo)
          (by
            simpa [afterBoundaryPayload,
              List.reverse_cons,
              List.reverse_append,
              List.append_assoc] using tailRun)
      simpa [Nat.mul_add, Nat.add_comm,
        Nat.add_left_comm, Nat.add_assoc] using
          complete

/-! ## Fixed controls and complete singleton field -/

/-- Consume the inner separator, inner finish, and outer separator after a
singleton boundary payload. -/
def boundaryControl_evalsInTime
    (outerState : OuterState)
    (input boundaryReverse boundaryScratch
      fieldReverse outputReverse output :
      List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl (.boundaryField .token))
        outerState
        (RecordWords.boundaryControlSuffix ++ input)
        boundaryReverse boundaryScratch
        fieldReverse outputReverse output
        innerState innerStacks)
      (some
        (cfg (.inl (.copyField .circles))
          { outerState with buffer := some false }
          input boundaryReverse boundaryScratch
          fieldReverse
          (RecordWords.boundaryControlSuffix.reverse ++
            outputReverse)
          output innerState innerStacks))
      5 := by
  have first :
      StateTransition.EvalsToInTime
        machine.step
        (cfg (.inl (.boundaryField .token))
          outerState
          (RecordWords.boundaryControlSuffix ++ input)
          boundaryReverse boundaryScratch
          fieldReverse outputReverse output
          innerState innerStacks)
        (some
          (cfg (.inl (.boundaryField .control))
            { outerState with buffer := some true }
            ([false, false, false, true,
                false, true, true, false] ++ input)
            boundaryReverse boundaryScratch
            fieldReverse
            (true :: false :: outputReverse)
            output innerState innerStacks))
        1 :=
    evalsToInTime_one machine.step
      (by
        simpa [RecordWords.boundaryControlSuffix,
          framedListPayload] using
          step_boundary_token_control outerState
            ([false, false, false, true,
                false, true, true, false] ++ input)
            boundaryReverse boundaryScratch
            fieldReverse outputReverse output
            innerState innerStacks)
  have second :
      StateTransition.EvalsToInTime
        machine.step
        (cfg (.inl (.boundaryField .control))
          { outerState with buffer := some true }
          ([false, false, false, true,
              false, true, true, false] ++ input)
          boundaryReverse boundaryScratch
          fieldReverse
          (true :: false :: outputReverse)
          output innerState innerStacks)
        (some
          (cfg (.inl (.boundaryField .token))
            { outerState with buffer := some false }
            ([false, true, false, true,
                true, false] ++ input)
            boundaryReverse boundaryScratch
            fieldReverse
            (false :: false :: true :: false ::
              outputReverse)
            output innerState innerStacks))
        1 :=
    evalsToInTime_one machine.step
      (by
        simpa using
          step_boundary_control_separator
            { outerState with buffer := some true }
            ([false, true, false, true,
                true, false] ++ input)
            boundaryReverse boundaryScratch
            fieldReverse
            (true :: false :: outputReverse)
            output innerState innerStacks)
  have third :
      StateTransition.EvalsToInTime
        machine.step
        (cfg (.inl (.boundaryField .token))
          { outerState with buffer := some false }
          ([false, true, false, true,
              true, false] ++ input)
          boundaryReverse boundaryScratch
          fieldReverse
          (false :: false :: true :: false ::
            outputReverse)
          output innerState innerStacks)
        (some
          (cfg (.inl (.boundaryField .control))
            { outerState with buffer := some true }
            ([false, true, true, false] ++ input)
            boundaryReverse boundaryScratch
            fieldReverse
            (true :: false :: false :: false ::
              true :: false :: outputReverse)
            output innerState innerStacks))
        1 :=
    evalsToInTime_one machine.step
      (by
        simpa using
          step_boundary_token_control
            { outerState with buffer := some false }
            ([false, true, true, false] ++ input)
            boundaryReverse boundaryScratch
            fieldReverse
            (false :: false :: true :: false ::
              outputReverse)
            output innerState innerStacks)
  have fourth :
      StateTransition.EvalsToInTime
        machine.step
        (cfg (.inl (.boundaryField .control))
          { outerState with buffer := some true }
          ([false, true, true, false] ++ input)
          boundaryReverse boundaryScratch
          fieldReverse
          (true :: false :: false :: false ::
            true :: false :: outputReverse)
          output innerState innerStacks)
        (some
          (cfg (.inl (.boundaryField .done))
            { outerState with buffer := some true }
            ([true, false] ++ input)
            boundaryReverse boundaryScratch
            fieldReverse
            (true :: false :: true :: false ::
              false :: false :: true :: false ::
              outputReverse)
            output innerState innerStacks))
        1 :=
    evalsToInTime_one machine.step
      (by
        simpa using
          step_boundary_control_finish
            { outerState with buffer := some true }
            ([true, false] ++ input)
            boundaryReverse boundaryScratch
            fieldReverse
            (true :: false :: false :: false ::
              true :: false :: outputReverse)
            output innerState innerStacks)
  have fifth :
      StateTransition.EvalsToInTime
        machine.step
        (cfg (.inl (.boundaryField .done))
          { outerState with buffer := some true }
          ([true, false] ++ input)
          boundaryReverse boundaryScratch
          fieldReverse
          (true :: false :: true :: false ::
            false :: false :: true :: false ::
            outputReverse)
          output innerState innerStacks)
        (some
          (cfg (.inl (.copyField .circles))
            { outerState with buffer := some false }
            input boundaryReverse boundaryScratch
            fieldReverse
            (false :: true :: true :: false ::
              true :: false :: false :: false ::
              true :: false :: outputReverse)
            output innerState innerStacks))
        1 :=
    evalsToInTime_one machine.step
      (by
        simpa using
          step_boundary_outer_separator
            { outerState with buffer := some true }
            input boundaryReverse boundaryScratch
            fieldReverse
            (true :: false :: true :: false ::
              false :: false :: true :: false ::
              outputReverse)
            output innerState innerStacks)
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
  simpa [RecordWords.boundaryControlSuffix,
    framedListPayload] using complete

/-- Complete exact scan of the canonical singleton boundary-count field.
It copies the frame literally and leaves the retained word reversed above
any pre-existing boundary stack suffix. -/
def boundaryField_evalsInTime
    (outerState : OuterState)
    (bits input boundaryReverse boundaryScratch
      fieldReverse outputReverse output :
      List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl (.boundaryField .token))
        outerState
        (RecordWords.fieldFrame [bits] ++ input)
        boundaryReverse boundaryScratch
        fieldReverse outputReverse output
        innerState innerStacks)
      (some
        (cfg (.inl (.copyField .circles))
          { outerState with buffer := some false }
          input
          (bits.reverse ++ boundaryReverse)
          boundaryScratch fieldReverse
          ((RecordWords.fieldFrame [bits]).reverse ++
            outputReverse)
          output innerState innerStacks))
      (2 * bits.length + 5) := by
  have payload :=
    scanBoundaryPayload_evalsInTime
      outerState bits
      (RecordWords.boundaryControlSuffix ++ input)
      boundaryReverse boundaryScratch
      fieldReverse outputReverse output
      innerState innerStacks
  have controls :=
    boundaryControl_evalsInTime
      (afterBoundaryPayload outerState bits)
      input (bits.reverse ++ boundaryReverse)
      boundaryScratch fieldReverse
      ((framedListPayload
          (framedListPayload bits)).reverse ++
        outputReverse)
      output innerState innerStacks
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step (2 * bits.length) 5
      (cfg (.inl (.boundaryField .token))
        outerState
        ((framedListPayload
            (framedListPayload bits) ++
          RecordWords.boundaryControlSuffix) ++ input)
        boundaryReverse boundaryScratch
        fieldReverse outputReverse output
        innerState innerStacks)
      (cfg (.inl (.boundaryField .token))
        (afterBoundaryPayload outerState bits)
        (RecordWords.boundaryControlSuffix ++ input)
        (bits.reverse ++ boundaryReverse)
        boundaryScratch fieldReverse
        ((framedListPayload
            (framedListPayload bits)).reverse ++
          outputReverse)
        output innerState innerStacks)
      (some
        (cfg (.inl (.copyField .circles))
          { outerState with buffer := some false }
          input
          (bits.reverse ++ boundaryReverse)
          boundaryScratch fieldReverse
          (RecordWords.boundaryControlSuffix.reverse ++
            (framedListPayload
                (framedListPayload bits)).reverse ++
              outputReverse)
          output innerState innerStacks))
      (by simpa [List.append_assoc] using payload)
      (by
        simpa [List.append_assoc] using controls)
  rw [RecordWords.singletonFieldFrame_eq]
  simpa [List.reverse_append,
    List.append_assoc, Nat.add_comm] using complete

end

end Undec.Core.Holant.Complexity.TM2BinaryBoundaryRecord
