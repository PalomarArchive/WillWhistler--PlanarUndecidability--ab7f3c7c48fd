module

public import Undec.Core.Holant.Complexity.TM2.BinaryBoundaryRecord.Transform

/-!
# Move changed-row words into their selected branch

This module bridges caller scratch order to the exact initial stack layout
of each independently audited branch.  It does not yet run either branch.
The invariants are expressed as genuine embedded `initList` stack families,
so the next layer can invoke the generic alternative/subroutine simulation
without an ad-hoc stack conversion theorem.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryBoundaryRecord

open Turing
open Undec.Core.Holant.Complexity.TM2Run

noncomputable section

/-- First branch's internal input word for one external Boolean word. -/
def firstInputWord (bits : List Bool) :
    List (firstAux.tm.Γ firstAux.tm.k₀) :=
  bits.map firstAux.inputAlphabet.invFun

/-- Second branch's internal input word for one external Boolean word. -/
def secondInputWord (bits : List Bool) :
    List (secondAux.tm.Γ secondAux.tm.k₀) :=
  bits.map secondAux.inputAlphabet.invFun

/-- Complete alternative stack family containing precisely an initial first
branch input. -/
def firstInitInnerStacks (bits : List Bool) :
    ∀ stack : inner.K,
      List (inner.Γ stack) :=
  TM2Composition.Layout.liftFirstStacks
    firstAux secondAux
    (Turing.initList firstAux.tm
      (firstInputWord bits)).stk

/-- Complete alternative stack family containing precisely an initial
second branch input. -/
def secondInitInnerStacks (bits : List Bool) :
    ∀ stack : inner.K,
      List (inner.Γ stack) :=
  TM2Composition.Layout.liftSecondStacks
    firstAux secondAux
    (Turing.initList secondAux.tm
      (secondInputWord bits)).stk

@[simp]
theorem firstInitInnerStacks_input
    (bits : List Bool) :
    firstInitInnerStacks bits firstInputStack =
      firstInputWord bits := by
  simp [firstInitInnerStacks, firstInputStack,
    firstInputWord, Turing.initList,
    TM2Composition.Layout.liftFirstStacks]

@[simp]
theorem secondInitInnerStacks_input
    (bits : List Bool) :
    secondInitInnerStacks bits secondInputStack =
      secondInputWord bits := by
  simp [secondInitInnerStacks, secondInputStack,
    secondInputWord, Turing.initList,
    TM2Composition.Layout.liftSecondStacks]

@[simp]
theorem firstInitInnerStacks_nil :
    firstInitInnerStacks [] = emptyInnerStacks := by
  funext stack
  cases stack with
  | inl stack =>
      by_cases h : stack = firstAux.tm.k₀
      · subst stack
        simp [firstInitInnerStacks,
          emptyInnerStacks, firstInputWord,
          Turing.initList,
          TM2Composition.Layout.liftFirstStacks]
      · simp [firstInitInnerStacks,
          emptyInnerStacks, firstInputWord,
          Turing.initList,
          TM2Composition.Layout.liftFirstStacks,
          h]
  | inr stack =>
      simp [firstInitInnerStacks,
        emptyInnerStacks,
        TM2Composition.Layout.liftFirstStacks]

@[simp]
theorem secondInitInnerStacks_nil :
    secondInitInnerStacks [] = emptyInnerStacks := by
  funext stack
  cases stack with
  | inl stack =>
      simp [secondInitInnerStacks,
        emptyInnerStacks,
        TM2Composition.Layout.liftSecondStacks]
  | inr stack =>
      cases stack with
      | inl stack =>
          by_cases h : stack = secondAux.tm.k₀
          · subst stack
            simp [secondInitInnerStacks,
              emptyInnerStacks, secondInputWord,
              Turing.initList,
              TM2Composition.Layout.liftSecondStacks]
          · simp [secondInitInnerStacks,
              emptyInnerStacks, secondInputWord,
              Turing.initList,
              TM2Composition.Layout.liftSecondStacks,
              h]
      | inr stack =>
          simp [secondInitInnerStacks,
            emptyInnerStacks,
            TM2Composition.Layout.liftSecondStacks]

/-- Pushing one translated symbol onto the selected first input updates the
semantic external prefix by one bit. -/
theorem firstInitInnerStacks_push
    (bit : Bool) (bits : List Bool) :
    Function.update
        (firstInitInnerStacks bits)
        firstInputStack
        (firstAux.inputAlphabet.symm bit ::
          firstInputWord bits) =
      firstInitInnerStacks (bit :: bits) := by
  funext stack
  cases stack with
  | inl stack =>
      by_cases h : stack = firstAux.tm.k₀
      · subst stack
        simp [firstInitInnerStacks,
          firstInputStack, firstInputWord,
          Turing.initList,
          TM2Composition.Layout.liftFirstStacks]
      · simp [firstInitInnerStacks,
          firstInputStack, firstInputWord,
          Turing.initList,
          TM2Composition.Layout.liftFirstStacks,
          h]
  | inr stack =>
      simp [firstInitInnerStacks,
        firstInputStack,
        TM2Composition.Layout.liftFirstStacks]

/-- Two consecutive pushes, exposed because a TM2 statement may fuse both
updates into one final `Function.update`. -/
theorem firstInitInnerStacks_push_two
    (first second : Bool) (bits : List Bool) :
    Function.update
        (firstInitInnerStacks bits)
        firstInputStack
        (firstAux.inputAlphabet.symm first ::
          firstAux.inputAlphabet.symm second ::
          firstInputWord bits) =
      firstInitInnerStacks
        (first :: second :: bits) := by
  funext stack
  cases stack with
  | inl stack =>
      by_cases h : stack = firstAux.tm.k₀
      · subst stack
        simp [firstInitInnerStacks,
          firstInputStack, firstInputWord,
          Turing.initList,
          TM2Composition.Layout.liftFirstStacks]
      · simp [firstInitInnerStacks,
          firstInputStack, firstInputWord,
          Turing.initList,
          TM2Composition.Layout.liftFirstStacks,
          h]
  | inr stack =>
      simp [firstInitInnerStacks,
        firstInputStack,
        TM2Composition.Layout.liftFirstStacks]

/-- Pushing one translated symbol onto the selected second input updates the
semantic external prefix by one bit. -/
theorem secondInitInnerStacks_push
    (bit : Bool) (bits : List Bool) :
    Function.update
        (secondInitInnerStacks bits)
        secondInputStack
        (secondAux.inputAlphabet.symm bit ::
          secondInputWord bits) =
      secondInitInnerStacks (bit :: bits) := by
  funext stack
  cases stack with
  | inl stack =>
      simp [secondInitInnerStacks,
        secondInputStack,
        TM2Composition.Layout.liftSecondStacks]
  | inr stack =>
      cases stack with
      | inl stack =>
          by_cases h : stack = secondAux.tm.k₀
          · subst stack
            simp [secondInitInnerStacks,
              secondInputStack, secondInputWord,
              Turing.initList,
              TM2Composition.Layout.liftSecondStacks]
          · simp [secondInitInnerStacks,
              secondInputStack, secondInputWord,
              Turing.initList,
              TM2Composition.Layout.liftSecondStacks,
              h]
      | inr stack =>
          simp [secondInitInnerStacks,
            secondInputStack,
            TM2Composition.Layout.liftSecondStacks]

/-! ## Local move transitions -/

theorem step_move_attachment_cons
    (outerState : OuterState)
    (bit : Bool)
    (stored accumulated input boundaryReverse
      boundaryScratch outputReverse output :
      List Bool) :
    machine.step
        (cfg (.inl (.moveField .attachment))
          outerState input boundaryReverse
          boundaryScratch (bit :: stored)
          outputReverse output
          inner.initialState
          (firstInitInnerStacks accumulated)) =
      some
        (cfg (.inl (.moveField .attachment))
          { outerState with buffer := some bit }
          input boundaryReverse boundaryScratch
          stored outputReverse output
          inner.initialState
          (firstInitInnerStacks
            (bit :: accumulated))) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, moveFieldStatement,
    storeOuter, recordStacks]
  rw [recordStacks_update_fieldReverse,
    recordStacks_update_innerStack,
    firstInitInnerStacks_push]
  rfl

theorem step_move_attachment_nil
    (outerState : OuterState)
    (accumulated input boundaryReverse
      boundaryScratch outputReverse output :
      List Bool) :
    machine.step
        (cfg (.inl (.moveField .attachment))
          outerState input boundaryReverse
          boundaryScratch [] outputReverse output
          inner.initialState
          (firstInitInnerStacks accumulated)) =
      some
        (cfg (.inl .pushBoundDelimiter)
          { outerState with buffer := none }
          input boundaryReverse boundaryScratch
          [] outputReverse output
          inner.initialState
          (firstInitInnerStacks accumulated)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, moveFieldStatement,
    storeOuter, recordStacks]
  rw [recordStacks_update_fieldReverse]
  rfl

theorem step_move_boundary_cons
    (outerState : OuterState)
    (bit : Bool)
    (stored accumulated input boundaryReverse
      boundaryScratch outputReverse output :
      List Bool) :
    machine.step
        (cfg (.inl (.moveField .boundaryFlag))
          outerState input boundaryReverse
          boundaryScratch (bit :: stored)
          outputReverse output
          inner.initialState
          (secondInitInnerStacks accumulated)) =
      some
        (cfg (.inl (.moveField .boundaryFlag))
          { outerState with buffer := some bit }
          input boundaryReverse boundaryScratch
          stored outputReverse output
          inner.initialState
          (secondInitInnerStacks
            (bit :: accumulated))) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, moveFieldStatement,
    storeOuter, recordStacks]
  rw [recordStacks_update_fieldReverse,
    recordStacks_update_innerStack,
    secondInitInnerStacks_push]
  rfl

theorem step_move_boundary_nil
    (outerState : OuterState)
    (accumulated input boundaryReverse
      boundaryScratch outputReverse output :
      List Bool) :
    machine.step
        (cfg (.inl (.moveField .boundaryFlag))
          outerState input boundaryReverse
          boundaryScratch [] outputReverse output
          inner.initialState
          (secondInitInnerStacks accumulated)) =
      some
        (cfg
          (.inr
            (.inr
              (.inl secondAux.tm.main)))
          { outerState with buffer := none }
          input boundaryReverse boundaryScratch
          [] outputReverse output
          inner.initialState
          (secondInitInnerStacks accumulated)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, moveFieldStatement,
    storeOuter, recordStacks]
  rw [recordStacks_update_fieldReverse]
  rfl

/-! ## Complete move runs -/

/-- Moving a reverse scratch word restores external order on the first
branch input. -/
def moveAttachment_evalsInTime
    (outerState : OuterState)
    (stored accumulated input boundaryReverse
      boundaryScratch outputReverse output :
      List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl (.moveField .attachment))
        outerState input boundaryReverse
        boundaryScratch stored outputReverse output
        inner.initialState
        (firstInitInnerStacks accumulated))
      (some
        (cfg (.inl .pushBoundDelimiter)
          { outerState with buffer := none }
          input boundaryReverse boundaryScratch
          [] outputReverse output
          inner.initialState
          (firstInitInnerStacks
            (stored.reverse ++ accumulated))))
      (stored.length + 1) := by
  induction stored generalizing outerState
      accumulated with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_move_attachment_nil outerState
            accumulated input boundaryReverse
            boundaryScratch outputReverse output))
  | cons bit stored induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_move_attachment_cons outerState bit
            stored accumulated input boundaryReverse
            boundaryScratch outputReverse output)
      have tailRun :=
        induction
          { outerState with buffer := some bit }
          (bit :: accumulated)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          _ _ _ firstStep tailRun
      simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using complete

/-- Moving a reverse scratch word restores external order on the second
branch input and enters that branch immediately. -/
def moveBoundary_evalsInTime
    (outerState : OuterState)
    (stored accumulated input boundaryReverse
      boundaryScratch outputReverse output :
      List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl (.moveField .boundaryFlag))
        outerState input boundaryReverse
        boundaryScratch stored outputReverse output
        inner.initialState
        (secondInitInnerStacks accumulated))
      (some
        (cfg
          (.inr
            (.inr
              (.inl secondAux.tm.main)))
          { outerState with buffer := none }
          input boundaryReverse boundaryScratch
          [] outputReverse output
          inner.initialState
          (secondInitInnerStacks
            (stored.reverse ++ accumulated))))
      (stored.length + 1) := by
  induction stored generalizing outerState
      accumulated with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_move_boundary_nil outerState
            accumulated input boundaryReverse
            boundaryScratch outputReverse output))
  | cons bit stored induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_move_boundary_cons outerState bit
            stored accumulated input boundaryReverse
            boundaryScratch outputReverse output)
      have tailRun :=
        induction
          { outerState with buffer := some bit }
          (bit :: accumulated)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          _ _ _ firstStep tailRun
      simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using complete

end

end Undec.Core.Holant.Complexity.TM2BinaryBoundaryRecord
