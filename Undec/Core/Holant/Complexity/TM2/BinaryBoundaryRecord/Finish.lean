module

public import Undec.Core.Holant.Complexity.TM2.BinaryBoundaryRecord.FieldRuns

/-!
# Tail copying, retained-boundary cleanup, and final output

The arbitrary port-row suffix is opaque to the fixed-record router: every
physical bit is copied literally.  Before the public halt, the machine
explicitly empties the retained boundary stack and then reverses the complete
accumulator onto the designated output stack.  The cleanup phase is necessary
for equality with the standard `Turing.haltList` endpoint.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryBoundaryRecord

open Turing
open Undec.Core.Holant.Complexity.TM2Run

noncomputable section

/-! ## Local tail-copy transitions -/

theorem step_copy_tail_cons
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
        (cfg (.inl .copyTail)
          outerState (bit :: input)
          boundaryReverse boundaryScratch
          fieldReverse outputReverse output
          innerState innerStacks) =
      some
        (cfg (.inl .copyTail)
          { outerState with buffer := some bit }
          input boundaryReverse boundaryScratch
          fieldReverse (bit :: outputReverse) output
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, storeOuter, recordStacks]
  rw [recordStacks_update_input,
    recordStacks_update_outputReverse]
  rfl

theorem step_copy_tail_nil
    (outerState : OuterState)
    (boundaryReverse boundaryScratch fieldReverse
      outputReverse output : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg (.inl .copyTail)
          outerState []
          boundaryReverse boundaryScratch
          fieldReverse outputReverse output
          innerState innerStacks) =
      some
        (cfg (.inl .dropBoundary)
          { outerState with buffer := none }
          [] boundaryReverse boundaryScratch
          fieldReverse outputReverse output
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, storeOuter, recordStacks]
  rw [recordStacks_update_input]
  rfl

/-! ## Local retained-boundary cleanup transitions -/

theorem step_drop_boundary_cons
    (outerState : OuterState)
    (bit : Bool)
    (remaining boundaryScratch fieldReverse
      outputReverse output : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg (.inl .dropBoundary)
          outerState [] (bit :: remaining)
          boundaryScratch fieldReverse
          outputReverse output
          innerState innerStacks) =
      some
        (cfg (.inl .dropBoundary)
          { outerState with buffer := some bit }
          [] remaining boundaryScratch fieldReverse
          outputReverse output
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, storeOuter, recordStacks]
  rw [recordStacks_update_boundaryReverse]
  rfl

theorem step_drop_boundary_nil
    (outerState : OuterState)
    (boundaryScratch fieldReverse outputReverse output :
      List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg (.inl .dropBoundary)
          outerState [] [] boundaryScratch
          fieldReverse outputReverse output
          innerState innerStacks) =
      some
        (cfg (.inl .emitOutput)
          { outerState with buffer := none }
          [] [] boundaryScratch fieldReverse
          outputReverse output
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, storeOuter, recordStacks]
  rw [recordStacks_update_boundaryReverse]
  rfl

/-! ## Local output transitions -/

theorem step_emit_output_cons
    (outerState : OuterState)
    (bit : Bool)
    (remaining output : List Bool) :
    machine.step
        (cfg (.inl .emitOutput)
          outerState [] [] [] []
          (bit :: remaining) output
          inner.initialState emptyInnerStacks) =
      some
        (cfg (.inl .emitOutput)
          { outerState with buffer := some bit }
          [] [] [] [] remaining (bit :: output)
          inner.initialState emptyInnerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, storeOuter, recordStacks]
  rw [recordStacks_update_outputReverse,
    recordStacks_update_output]
  rfl

theorem step_emit_output_nil
    (outerState : OuterState)
    (output : List Bool) :
    machine.step
        (cfg (.inl .emitOutput)
          outerState [] [] [] [] [] output
          inner.initialState emptyInnerStacks) =
      some (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    Turing.haltList, machine, cfg,
    TM2Subroutine.program, outerProgram,
    storeOuter, resetState, recordStacks]
  rw [recordStacks_update_outputReverse]
  congr 2
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;> rfl
  | inr stack =>
      simp [emptyInnerStacks]

/-! ## Complete finishing passes -/

/-- Copy an arbitrary physical suffix into the reverse accumulator. -/
def copyTail_evalsInTime
    (outerState : OuterState)
    (tail boundaryReverse boundaryScratch
      fieldReverse outputReverse output :
      List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .copyTail)
        outerState tail boundaryReverse
        boundaryScratch fieldReverse
        outputReverse output innerState innerStacks)
      (some
        (cfg (.inl .dropBoundary)
          { outerState with buffer := none }
          [] boundaryReverse boundaryScratch
          fieldReverse
          (tail.reverse ++ outputReverse)
          output innerState innerStacks))
      (tail.length + 1) := by
  induction tail generalizing outerState
      outputReverse with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_copy_tail_nil outerState
            boundaryReverse boundaryScratch
            fieldReverse outputReverse output
            innerState innerStacks))
  | cons bit tail induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_copy_tail_cons outerState bit tail
            boundaryReverse boundaryScratch
            fieldReverse outputReverse output
            innerState innerStacks)
      have tailRun :=
        induction
          { outerState with buffer := some bit }
          (bit :: outputReverse)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (tail.length + 1)
          _ _ _ firstStep tailRun
      simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using complete

/-- Empty the retained boundary stack before public output. -/
def dropBoundary_evalsInTime
    (outerState : OuterState)
    (boundary boundaryScratch fieldReverse
      outputReverse output : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .dropBoundary)
        outerState [] boundary boundaryScratch
        fieldReverse outputReverse output
        innerState innerStacks)
      (some
        (cfg (.inl .emitOutput)
          { outerState with buffer := none }
          [] [] boundaryScratch fieldReverse
          outputReverse output innerState innerStacks))
      (boundary.length + 1) := by
  induction boundary generalizing outerState with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_drop_boundary_nil outerState
            boundaryScratch fieldReverse
            outputReverse output innerState
            innerStacks))
  | cons bit boundary induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_drop_boundary_cons outerState bit
            boundary boundaryScratch fieldReverse
            outputReverse output innerState
            innerStacks)
      have tailRun :=
        induction
          { outerState with buffer := some bit }
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (boundary.length + 1)
          _ _ _ firstStep tailRun
      simpa [Nat.add_assoc] using complete

/-- Reverse the complete accumulator onto the public output stack. -/
def emitOutput_evalsInTime
    (outerState : OuterState)
    (stored output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .emitOutput)
        outerState [] [] [] [] stored output
        inner.initialState emptyInnerStacks)
      (some
        (Turing.haltList machine
          (stored.reverse ++ output)))
      (stored.length + 1) := by
  induction stored generalizing outerState output with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_emit_output_nil outerState output))
  | cons bit stored induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_emit_output_cons outerState bit
            stored output)
      have tailRun :=
        induction
          { outerState with buffer := some bit }
          (bit :: output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          _ _ _ firstStep tailRun
      simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using complete

/-- Complete opaque-tail and output phase, including cleanup of the retained
boundary word. -/
def finish_evalsInTime
    (outerState : OuterState)
    (tail boundaryReverse outputReverse output :
      List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .copyTail)
        outerState tail boundaryReverse [] []
        outputReverse output
        inner.initialState emptyInnerStacks)
      (some
        (Turing.haltList machine
          (outputReverse.reverse ++ tail ++ output)))
      ((tail.length + 1) +
        (boundaryReverse.length + 1) +
        ((tail.reverse ++ outputReverse).length + 1)) := by
  have copied :=
    copyTail_evalsInTime outerState tail
      boundaryReverse [] [] outputReverse output
      inner.initialState emptyInnerStacks
  have dropped :=
    dropBoundary_evalsInTime
      { outerState with buffer := none }
      boundaryReverse [] []
      (tail.reverse ++ outputReverse)
      output inner.initialState emptyInnerStacks
  have emitted :=
    emitOutput_evalsInTime
      { { outerState with buffer := none } with
        buffer := none }
      (tail.reverse ++ outputReverse) output
  have firstTwo :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _ copied dropped
  have complete :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      firstTwo
      emitted
  simpa [List.reverse_append,
    List.reverse_reverse, List.append_assoc,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

end

end Undec.Core.Holant.Complexity.TM2BinaryBoundaryRecord
