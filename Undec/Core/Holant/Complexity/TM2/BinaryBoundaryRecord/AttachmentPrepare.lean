module

public import Undec.Core.Holant.Complexity.TM2.BinaryBoundaryRecord.Move

/-!
# Prepare the shared-bound attachment call

The attachment branch expects the product encoding of the retained boundary
word and the extracted attachment-row word.  This module proves the exact
caller run which:

1. pushes the product delimiter;
2. copies the retained reverse boundary into its framed first component;
3. restores the retained boundary stack; and
4. enters the first alternative branch with a genuine embedded initial
   configuration.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryBoundaryRecord

open Turing
open Undec.Core.Holant.Complexity.TM2Run

noncomputable section

/-! ## Local prefix-builder transitions -/

theorem step_push_bound_delimiter
    (outerState : OuterState)
    (rowWord input boundaryReverse boundaryScratch
      outputReverse output : List Bool) :
    machine.step
        (cfg (.inl .pushBoundDelimiter)
          outerState input boundaryReverse
          boundaryScratch [] outputReverse output
          inner.initialState
          (firstInitInnerStacks rowWord)) =
      some
        (cfg (.inl .buildBound)
          outerState input boundaryReverse
          boundaryScratch [] outputReverse output
          inner.initialState
          (firstInitInnerStacks
            (true :: rowWord))) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, recordStacks]
  rw [recordStacks_update_innerStack,
    firstInitInnerStacks_push]
  rfl

theorem step_build_bound_cons
    (outerState : OuterState)
    (bit : Bool)
    (stored accumulated input boundaryScratch
      outputReverse output : List Bool) :
    machine.step
        (cfg (.inl .buildBound)
          outerState input (bit :: stored)
          boundaryScratch [] outputReverse output
          inner.initialState
          (firstInitInnerStacks accumulated)) =
      some
        (cfg (.inl .buildBound)
          { outerState with buffer := some bit }
          input stored (bit :: boundaryScratch)
          [] outputReverse output
          inner.initialState
          (firstInitInnerStacks
            (false :: bit :: accumulated))) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, storeOuter, recordStacks]
  rw [recordStacks_update_boundaryReverse,
    recordStacks_update_boundaryScratch,
    recordStacks_update_innerStack,
    firstInitInnerStacks_push_two]
  rfl

theorem step_build_bound_nil
    (outerState : OuterState)
    (accumulated input boundaryScratch
      outputReverse output : List Bool) :
    machine.step
        (cfg (.inl .buildBound)
          outerState input [] boundaryScratch
          [] outputReverse output
          inner.initialState
          (firstInitInnerStacks accumulated)) =
      some
        (cfg (.inl .restoreBound)
          { outerState with buffer := none }
          input [] boundaryScratch
          [] outputReverse output
          inner.initialState
          (firstInitInnerStacks accumulated)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, storeOuter, recordStacks]
  rw [recordStacks_update_boundaryReverse]
  rfl

theorem step_restore_bound_cons
    (outerState : OuterState)
    (bit : Bool)
    (stored accumulated rowInput input
      outputReverse output : List Bool) :
    machine.step
        (cfg (.inl .restoreBound)
          outerState input accumulated
          (bit :: stored) [] outputReverse output
          inner.initialState
          (firstInitInnerStacks rowInput)) =
      some
        (cfg (.inl .restoreBound)
          { outerState with buffer := some bit }
          input (bit :: accumulated)
          stored [] outputReverse output
          inner.initialState
          (firstInitInnerStacks rowInput)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, storeOuter, recordStacks]
  rw [recordStacks_update_boundaryScratch,
    recordStacks_update_boundaryReverse]
  rfl

theorem step_restore_bound_nil
    (outerState : OuterState)
    (accumulated rowInput input outputReverse output :
      List Bool) :
    machine.step
        (cfg (.inl .restoreBound)
          outerState input accumulated []
          [] outputReverse output
          inner.initialState
          (firstInitInnerStacks rowInput)) =
      some
        (cfg
          (.inr (.inl firstAux.tm.main))
          { buffer := none, action := .attachment }
          input accumulated [] []
          outputReverse output
          inner.initialState
          (firstInitInnerStacks rowInput)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, storeOuter, recordStacks]
  rw [recordStacks_update_boundaryScratch]
  rfl

/-! ## Complete prefix construction and restoration -/

def buildBound_evalsInTime
    (outerState : OuterState)
    (stored accumulated input boundaryScratch
      outputReverse output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .buildBound)
        outerState input stored boundaryScratch
        [] outputReverse output
        inner.initialState
        (firstInitInnerStacks accumulated))
      (some
        (cfg (.inl .restoreBound)
          { outerState with buffer := none }
          input []
          (stored.reverse ++ boundaryScratch)
          [] outputReverse output
          inner.initialState
          (firstInitInnerStacks
            (framedListPayload stored.reverse ++
              accumulated))))
      (stored.length + 1) := by
  induction stored generalizing outerState
      accumulated boundaryScratch with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_build_bound_nil outerState
            accumulated input boundaryScratch
            outputReverse output))
  | cons bit stored induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_build_bound_cons outerState bit
            stored accumulated input boundaryScratch
            outputReverse output)
      have tailRun :=
        induction
          { outerState with buffer := some bit }
          (false :: bit :: accumulated)
          (bit :: boundaryScratch)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          _ _ _ firstStep tailRun
      simpa [framedListPayload, List.reverse_cons, List.append_assoc, Nat.add_assoc] using complete

def restoreBound_evalsInTime
    (outerState : OuterState)
    (stored accumulated rowInput input
      outputReverse output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .restoreBound)
        outerState input accumulated stored
        [] outputReverse output
        inner.initialState
        (firstInitInnerStacks rowInput))
      (some
        (cfg
          (.inr (.inl firstAux.tm.main))
          { buffer := none, action := .attachment }
          input (stored.reverse ++ accumulated)
          [] [] outputReverse output
          inner.initialState
          (firstInitInnerStacks rowInput)))
      (stored.length + 1) := by
  induction stored generalizing outerState
      accumulated with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_restore_bound_nil outerState
            accumulated rowInput input
            outputReverse output))
  | cons bit stored induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_restore_bound_cons outerState
            bit stored accumulated rowInput
            input outputReverse output)
      have tailRun :=
        induction
          { outerState with buffer := some bit }
          (bit :: accumulated)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          _ _ _ firstStep tailRun
      simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using complete

/-- Complete attachment-call preparation from the retained boundary word and
the extracted canonical row word. -/
def prepareAttachment_evalsInTime
    (outerState : OuterState)
    (boundary rowWord input outputReverse output :
      List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .pushBoundDelimiter)
        outerState input boundary.reverse []
        [] outputReverse output
        inner.initialState
        (firstInitInnerStacks rowWord))
      (some
        (cfg
          (.inr (.inl firstAux.tm.main))
          { buffer := none, action := .attachment }
          input boundary.reverse [] []
          outputReverse output
          inner.initialState
          (firstInitInnerStacks
            (productFirstFrame boundary ++ rowWord))))
      (2 * boundary.length + 3) := by
  have delimiter :=
    evalsToInTime_one machine.step
      (step_push_bound_delimiter outerState
        rowWord input boundary.reverse []
        outputReverse output)
  have build :=
    buildBound_evalsInTime outerState
      boundary.reverse (true :: rowWord)
      input [] outputReverse output
  have restore :=
    restoreBound_evalsInTime
      { outerState with buffer := none }
      boundary [] (productFirstFrame boundary ++ rowWord)
      input outputReverse output
  simp only [List.reverse_reverse, List.append_nil] at build
  simp only [TM2BinaryAttachmentRow.productFirstFrame_eq_payload_append,
    List.append_assoc, List.singleton_append] at restore
  have firstTwo :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      delimiter
      build
  have complete :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      firstTwo
      restore
  simpa [
    TM2BinaryAttachmentRow.productFirstFrame_eq_payload_append,
    two_mul, List.append_assoc,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

end

end Undec.Core.Holant.Complexity.TM2BinaryBoundaryRecord
