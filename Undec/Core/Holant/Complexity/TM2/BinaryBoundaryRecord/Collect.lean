module

public import Undec.Core.Holant.Complexity.TM2.BinaryBoundaryRecord.Calls

/-!
# Collect and reframe branch results

Each imported branch returns an internal output-stack word.  This module
proves that the host converts that word back through the branch alphabet
equivalence, adds exactly one outer field separator, restores empty inner
state, and advances to the correct fixed-record phase.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryBoundaryRecord

open Turing
open Undec.Core.Holant.Complexity.TM2Run

noncomputable section

/-- Alternative stack family after the first branch halts with the supplied
external output bits. -/
def firstReturnInnerStacks (bits : List Bool) :
    ∀ stack : inner.K,
      List (inner.Γ stack) :=
  (TM2Alternative.firstReturnCfg firstAux secondAux
    (Turing.haltList firstAux.tm
      (bits.map firstAux.outputAlphabet.invFun))).stk

/-- Alternative stack family after the second branch halts with the supplied
external output bits. -/
def secondReturnInnerStacks (bits : List Bool) :
    ∀ stack : inner.K,
      List (inner.Γ stack) :=
  (TM2Composition.Layout.liftSecondCfg
    firstAux secondAux
    (Turing.haltList secondAux.tm
      (bits.map secondAux.outputAlphabet.invFun))).stk

@[simp]
theorem firstReturnInnerStacks_output
    (bits : List Bool) :
    firstReturnInnerStacks bits firstOutputStack =
      bits.map firstAux.outputAlphabet.invFun := by
  simp [firstReturnInnerStacks,
    firstOutputStack,
    TM2Alternative.firstReturnCfg,
    TM2Composition.Layout.liftFirstCfg,
    TM2Composition.Layout.liftFirstStacks,
    Turing.haltList]

@[simp]
theorem secondReturnInnerStacks_output
    (bits : List Bool) :
    secondReturnInnerStacks bits secondOutputStack =
      bits.map secondAux.outputAlphabet.invFun := by
  simp [secondReturnInnerStacks,
    secondOutputStack,
    TM2Composition.Layout.liftSecondCfg,
    TM2Composition.Layout.liftSecondStacks,
    Turing.haltList]

@[simp]
theorem firstReturnInnerStacks_nil :
    firstReturnInnerStacks [] = emptyInnerStacks := by
  funext stack
  cases stack with
  | inl stack =>
      by_cases h : stack = firstAux.tm.k₁
      · subst stack
        simp [firstReturnInnerStacks,
          emptyInnerStacks,
          TM2Alternative.firstReturnCfg,
          TM2Composition.Layout.liftFirstCfg,
          TM2Composition.Layout.liftFirstStacks,
          Turing.haltList]
      · simp [firstReturnInnerStacks,
          emptyInnerStacks,
          TM2Alternative.firstReturnCfg,
          TM2Composition.Layout.liftFirstCfg,
          TM2Composition.Layout.liftFirstStacks,
          Turing.haltList, h]
  | inr stack =>
      simp [firstReturnInnerStacks,
        emptyInnerStacks,
        TM2Alternative.firstReturnCfg,
        TM2Composition.Layout.liftFirstCfg,
        TM2Composition.Layout.liftFirstStacks,
        Turing.haltList]

@[simp]
theorem secondReturnInnerStacks_nil :
    secondReturnInnerStacks [] = emptyInnerStacks := by
  funext stack
  cases stack with
  | inl stack =>
      simp [secondReturnInnerStacks,
        emptyInnerStacks,
        TM2Composition.Layout.liftSecondCfg,
        TM2Composition.Layout.liftSecondStacks,
        Turing.haltList]
  | inr stack =>
      cases stack with
      | inl stack =>
          by_cases h : stack = secondAux.tm.k₁
          · subst stack
            simp [secondReturnInnerStacks,
              emptyInnerStacks,
              TM2Composition.Layout.liftSecondCfg,
              TM2Composition.Layout.liftSecondStacks,
              Turing.haltList]
          · simp [secondReturnInnerStacks,
              emptyInnerStacks,
              TM2Composition.Layout.liftSecondCfg,
              TM2Composition.Layout.liftSecondStacks,
              Turing.haltList, h]
      | inr stack =>
          simp [secondReturnInnerStacks,
            emptyInnerStacks,
            TM2Composition.Layout.liftSecondCfg,
            TM2Composition.Layout.liftSecondStacks,
            Turing.haltList]

/-- Updating an empty alternative stack by another empty stack changes
nothing. -/
@[simp]
theorem emptyInnerStacks_update_empty
    (stack : inner.K) :
    Function.update emptyInnerStacks stack [] =
      emptyInnerStacks := by
  funext target
  by_cases h : target = stack
  · subst target
    simp [emptyInnerStacks]
  · rw [Function.update_of_ne h]

theorem firstReturnInnerStacks_pop
    (bit : Bool) (bits : List Bool) :
    Function.update
        (firstReturnInnerStacks (bit :: bits))
        firstOutputStack
        (bits.map firstAux.outputAlphabet.symm) =
      firstReturnInnerStacks bits := by
  funext stack
  cases stack with
  | inl stack =>
      by_cases h : stack = firstAux.tm.k₁
      · subst stack
        simp [firstReturnInnerStacks,
          firstOutputStack,
          TM2Alternative.firstReturnCfg,
          TM2Composition.Layout.liftFirstCfg,
          TM2Composition.Layout.liftFirstStacks,
          Turing.haltList]
      · simp [firstReturnInnerStacks,
          firstOutputStack,
          TM2Alternative.firstReturnCfg,
          TM2Composition.Layout.liftFirstCfg,
          TM2Composition.Layout.liftFirstStacks,
          Turing.haltList, h]
  | inr stack =>
      simp [firstReturnInnerStacks,
        firstOutputStack,
        TM2Alternative.firstReturnCfg,
        TM2Composition.Layout.liftFirstCfg,
        TM2Composition.Layout.liftFirstStacks,
        Turing.haltList]

theorem secondReturnInnerStacks_pop
    (bit : Bool) (bits : List Bool) :
    Function.update
        (secondReturnInnerStacks (bit :: bits))
        secondOutputStack
        (bits.map secondAux.outputAlphabet.symm) =
      secondReturnInnerStacks bits := by
  funext stack
  cases stack with
  | inl stack =>
      simp [secondReturnInnerStacks,
        secondOutputStack,
        TM2Composition.Layout.liftSecondCfg,
        TM2Composition.Layout.liftSecondStacks,
        Turing.haltList]
  | inr stack =>
      cases stack with
      | inl stack =>
          by_cases h : stack = secondAux.tm.k₁
          · subst stack
            simp [secondReturnInnerStacks,
              secondOutputStack,
              TM2Composition.Layout.liftSecondCfg,
              TM2Composition.Layout.liftSecondStacks,
              Turing.haltList]
          · simp [secondReturnInnerStacks,
              secondOutputStack,
              TM2Composition.Layout.liftSecondCfg,
              TM2Composition.Layout.liftSecondStacks,
              Turing.haltList, h]
      | inr stack =>
          simp [secondReturnInnerStacks,
            secondOutputStack,
            TM2Composition.Layout.liftSecondCfg,
            TM2Composition.Layout.liftSecondStacks,
            Turing.haltList]

/-! ## Dispatch and local collection transitions -/

theorem step_collect_dispatch_attachment
    (buffer : Option Bool)
    (input boundaryReverse boundaryScratch
      fieldReverse outputReverse output :
      List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg (.inl .collectDispatch)
          { buffer := buffer, action := .attachment }
          input boundaryReverse boundaryScratch
          fieldReverse outputReverse output
          innerState innerStacks) =
      some
        (cfg (.inl (.collect .attachment))
          { buffer := buffer, action := .attachment }
          input boundaryReverse boundaryScratch
          fieldReverse outputReverse output
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram]
  rfl

theorem step_collect_dispatch_boundary
    (buffer : Option Bool)
    (input boundaryReverse boundaryScratch
      fieldReverse outputReverse output :
      List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg (.inl .collectDispatch)
          { buffer := buffer, action := .boundaryFlag }
          input boundaryReverse boundaryScratch
          fieldReverse outputReverse output
          innerState innerStacks) =
      some
        (cfg (.inl (.collect .boundaryFlag))
          { buffer := buffer, action := .boundaryFlag }
          input boundaryReverse boundaryScratch
          fieldReverse outputReverse output
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram]
  rfl

theorem step_collect_attachment_cons
    (outerState : OuterState)
    (innerState : inner.σ)
    (bit : Bool) (bits : List Bool)
    (input boundaryReverse boundaryScratch
      fieldReverse outputReverse output :
      List Bool) :
    machine.step
        (cfg (.inl (.collect .attachment))
          outerState input boundaryReverse
          boundaryScratch fieldReverse
          outputReverse output
          innerState
          (firstReturnInnerStacks (bit :: bits))) =
      some
        (cfg (.inl (.collect .attachment))
          { outerState with buffer := some bit }
          input boundaryReverse boundaryScratch
          fieldReverse
          (bit :: false :: outputReverse)
          output innerState
          (firstReturnInnerStacks bits)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, collectStatement,
    storeFirstOutput, recordStacks]
  rw [recordStacks_update_innerStack,
    firstReturnInnerStacks_pop]
  rw [recordStacks_update_outputReverse]
  rfl

theorem step_collect_attachment_nil
    (outerState : OuterState)
    (innerState : inner.σ)
    (input boundaryReverse boundaryScratch
      fieldReverse outputReverse output :
      List Bool) :
    machine.step
        (cfg (.inl (.collect .attachment))
          outerState input boundaryReverse
          boundaryScratch fieldReverse
          outputReverse output
          innerState (firstReturnInnerStacks [])) =
      some
        (cfg (.inl (.copyField .pairing))
          initialOuterState input boundaryReverse
          boundaryScratch fieldReverse
          (false :: true :: outputReverse)
          output inner.initialState
          emptyInnerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, collectStatement,
    storeFirstOutput, recordStacks,
    emptyInnerStacks]
  rw [recordStacks_update_innerStack]
  rw [emptyInnerStacks_update_empty]
  rw [recordStacks_update_outputReverse]
  rfl

theorem step_collect_boundary_cons
    (outerState : OuterState)
    (innerState : inner.σ)
    (bit : Bool) (bits : List Bool)
    (input boundaryReverse boundaryScratch
      fieldReverse outputReverse output :
      List Bool) :
    machine.step
        (cfg (.inl (.collect .boundaryFlag))
          outerState input boundaryReverse
          boundaryScratch fieldReverse
          outputReverse output
          innerState
          (secondReturnInnerStacks (bit :: bits))) =
      some
        (cfg (.inl (.collect .boundaryFlag))
          { outerState with buffer := some bit }
          input boundaryReverse boundaryScratch
          fieldReverse
          (bit :: false :: outputReverse)
          output innerState
          (secondReturnInnerStacks bits)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, collectStatement,
    storeSecondOutput, recordStacks]
  rw [recordStacks_update_innerStack,
    secondReturnInnerStacks_pop]
  rw [recordStacks_update_outputReverse]
  rfl

theorem step_collect_boundary_nil
    (outerState : OuterState)
    (innerState : inner.σ)
    (input boundaryReverse boundaryScratch
      fieldReverse outputReverse output :
      List Bool) :
    machine.step
        (cfg (.inl (.collect .boundaryFlag))
          outerState input boundaryReverse
          boundaryScratch fieldReverse
          outputReverse output
          innerState (secondReturnInnerStacks [])) =
      some
        (cfg (.inl .copyTail)
          initialOuterState input boundaryReverse
          boundaryScratch fieldReverse
          (false :: true :: outputReverse)
          output inner.initialState
          emptyInnerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, collectStatement,
    storeSecondOutput, recordStacks,
    emptyInnerStacks]
  rw [recordStacks_update_innerStack]
  rw [emptyInnerStacks_update_empty]
  rw [recordStacks_update_outputReverse]
  rfl

/-! ## Complete result reframing -/

def collectAttachment_evalsInTime
    (outerState : OuterState)
    (innerState : inner.σ)
    (bits input boundaryReverse boundaryScratch
      fieldReverse outputReverse output :
      List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl (.collect .attachment))
        outerState input boundaryReverse
        boundaryScratch fieldReverse
        outputReverse output innerState
        (firstReturnInnerStacks bits))
      (some
        (cfg (.inl (.copyField .pairing))
          initialOuterState input boundaryReverse
          boundaryScratch fieldReverse
          ((framedListPayload bits ++
              [true, false]).reverse ++
            outputReverse)
          output inner.initialState
          emptyInnerStacks))
      (bits.length + 1) := by
  induction bits generalizing outerState
      outputReverse with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_collect_attachment_nil
            outerState innerState input
            boundaryReverse boundaryScratch
            fieldReverse outputReverse output))
  | cons bit bits induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_collect_attachment_cons
            outerState innerState bit bits input
            boundaryReverse boundaryScratch
            fieldReverse outputReverse output)
      have tailRun :=
        induction
          { outerState with buffer := some bit }
          (bit :: false :: outputReverse)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (bits.length + 1)
          _ _ _ firstStep tailRun
      simpa [framedListPayload, List.reverse_cons, List.reverse_append,
        List.append_assoc, Nat.add_assoc] using complete

def collectBoundary_evalsInTime
    (outerState : OuterState)
    (innerState : inner.σ)
    (bits input boundaryReverse boundaryScratch
      fieldReverse outputReverse output :
      List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl (.collect .boundaryFlag))
        outerState input boundaryReverse
        boundaryScratch fieldReverse
        outputReverse output innerState
        (secondReturnInnerStacks bits))
      (some
        (cfg (.inl .copyTail)
          initialOuterState input boundaryReverse
          boundaryScratch fieldReverse
          ((framedListPayload bits ++
              [true, false]).reverse ++
            outputReverse)
          output inner.initialState
          emptyInnerStacks))
      (bits.length + 1) := by
  induction bits generalizing outerState
      outputReverse with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_collect_boundary_nil
            outerState innerState input
            boundaryReverse boundaryScratch
            fieldReverse outputReverse output))
  | cons bit bits induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_collect_boundary_cons
            outerState innerState bit bits input
            boundaryReverse boundaryScratch
            fieldReverse outputReverse output)
      have tailRun :=
        induction
          { outerState with buffer := some bit }
          (bit :: false :: outputReverse)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (bits.length + 1)
          _ _ _ firstStep tailRun
      simpa [framedListPayload, List.reverse_cons, List.reverse_append,
        List.append_assoc, Nat.add_assoc] using complete

end

end Undec.Core.Holant.Complexity.TM2BinaryBoundaryRecord
