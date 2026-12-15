module

public import Undec.Core.Holant.Complexity.TM2.BinaryBoundaryRecord.Machine
public import Undec.Core.Holant.Complexity.TM2.BinaryBoundaryRecord.Representation

/-!
# Local transition audit for the fixed boundary-record machine

This module proves the caller-visible one-step equations before any
recursive run or imported subroutine theorem is used.  Each equation keeps
all six caller stacks and the complete dependent inner stack family
explicit.  That separation makes it possible to audit framing, stack order,
and finite-control changes without entering either embedded row program.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryBoundaryRecord

open Turing
open Undec.Core.Holant.Complexity.TM2Run

noncomputable section

/-! ## Caller-stack projections -/

@[simp]
theorem recordStacks_input
    (input boundaryReverse boundaryScratch
      fieldReverse outputReverse output :
      List Bool)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    recordStacks input boundaryReverse
        boundaryScratch fieldReverse
        outputReverse output innerStacks
        (.inl .input) =
      input :=
  rfl

@[simp]
theorem recordStacks_boundaryReverse
    (input boundaryReverse boundaryScratch
      fieldReverse outputReverse output :
      List Bool)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    recordStacks input boundaryReverse
        boundaryScratch fieldReverse
        outputReverse output innerStacks
        (.inl .boundaryReverse) =
      boundaryReverse :=
  rfl

@[simp]
theorem recordStacks_boundaryScratch
    (input boundaryReverse boundaryScratch
      fieldReverse outputReverse output :
      List Bool)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    recordStacks input boundaryReverse
        boundaryScratch fieldReverse
        outputReverse output innerStacks
        (.inl .boundaryScratch) =
      boundaryScratch :=
  rfl

@[simp]
theorem recordStacks_fieldReverse
    (input boundaryReverse boundaryScratch
      fieldReverse outputReverse output :
      List Bool)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    recordStacks input boundaryReverse
        boundaryScratch fieldReverse
        outputReverse output innerStacks
        (.inl .fieldReverse) =
      fieldReverse :=
  rfl

@[simp]
theorem recordStacks_outputReverse
    (input boundaryReverse boundaryScratch
      fieldReverse outputReverse output :
      List Bool)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    recordStacks input boundaryReverse
        boundaryScratch fieldReverse
        outputReverse output innerStacks
        (.inl .outputReverse) =
      outputReverse :=
  rfl

@[simp]
theorem recordStacks_output
    (input boundaryReverse boundaryScratch
      fieldReverse outputReverse output :
      List Bool)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    recordStacks input boundaryReverse
        boundaryScratch fieldReverse
        outputReverse output innerStacks
        (.inl .output) =
      output :=
  rfl

@[simp]
theorem recordStacks_inner
    (input boundaryReverse boundaryScratch
      fieldReverse outputReverse output :
      List Bool)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack))
    (stack : inner.K) :
    recordStacks input boundaryReverse
        boundaryScratch fieldReverse
        outputReverse output innerStacks
        (.inr stack) =
      innerStacks stack :=
  rfl

/-! ## Caller-stack update equations -/

@[simp]
theorem recordStacks_update_input
    (input replacement boundaryReverse boundaryScratch
      fieldReverse outputReverse output :
      List Bool)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    Function.update
        (recordStacks input boundaryReverse
          boundaryScratch fieldReverse
          outputReverse output innerStacks)
        (.inl .input) replacement =
      recordStacks replacement boundaryReverse
        boundaryScratch fieldReverse
        outputReverse output innerStacks := by
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;> simp [recordStacks]
  | inr stack =>
      simp [recordStacks]

@[simp]
theorem recordStacks_update_boundaryReverse
    (input boundaryReverse replacement boundaryScratch
      fieldReverse outputReverse output :
      List Bool)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    Function.update
        (recordStacks input boundaryReverse
          boundaryScratch fieldReverse
          outputReverse output innerStacks)
        (.inl .boundaryReverse) replacement =
      recordStacks input replacement
        boundaryScratch fieldReverse
        outputReverse output innerStacks := by
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;> simp [recordStacks]
  | inr stack =>
      simp [recordStacks]

@[simp]
theorem recordStacks_update_boundaryScratch
    (input boundaryReverse boundaryScratch replacement
      fieldReverse outputReverse output :
      List Bool)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    Function.update
        (recordStacks input boundaryReverse
          boundaryScratch fieldReverse
          outputReverse output innerStacks)
        (.inl .boundaryScratch) replacement =
      recordStacks input boundaryReverse
        replacement fieldReverse
        outputReverse output innerStacks := by
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;> simp [recordStacks]
  | inr stack =>
      simp [recordStacks]

@[simp]
theorem recordStacks_update_fieldReverse
    (input boundaryReverse boundaryScratch
      fieldReverse replacement outputReverse output :
      List Bool)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    Function.update
        (recordStacks input boundaryReverse
          boundaryScratch fieldReverse
          outputReverse output innerStacks)
        (.inl .fieldReverse) replacement =
      recordStacks input boundaryReverse
        boundaryScratch replacement
        outputReverse output innerStacks := by
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;> simp [recordStacks]
  | inr stack =>
      simp [recordStacks]

@[simp]
theorem recordStacks_update_outputReverse
    (input boundaryReverse boundaryScratch
      fieldReverse outputReverse replacement output :
      List Bool)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    Function.update
        (recordStacks input boundaryReverse
          boundaryScratch fieldReverse
          outputReverse output innerStacks)
        (.inl .outputReverse) replacement =
      recordStacks input boundaryReverse
        boundaryScratch fieldReverse
        replacement output innerStacks := by
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;> simp [recordStacks]
  | inr stack =>
      simp [recordStacks]

@[simp]
theorem recordStacks_update_output
    (input boundaryReverse boundaryScratch
      fieldReverse outputReverse output replacement :
      List Bool)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    Function.update
        (recordStacks input boundaryReverse
          boundaryScratch fieldReverse
          outputReverse output innerStacks)
        (.inl .output) replacement =
      recordStacks input boundaryReverse
        boundaryScratch fieldReverse
        outputReverse replacement innerStacks := by
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;> simp [recordStacks]
  | inr stack =>
      simp [recordStacks]

@[simp]
theorem recordStacks_update_innerStack
    (input boundaryReverse boundaryScratch
      fieldReverse outputReverse output :
      List Bool)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack))
    (stack : inner.K)
    (replacement : List (inner.Γ stack)) :
    Function.update
        (recordStacks input boundaryReverse
          boundaryScratch fieldReverse
          outputReverse output innerStacks)
        (.inr stack) replacement =
      recordStacks input boundaryReverse
        boundaryScratch fieldReverse
        outputReverse output
        (Function.update innerStacks
          stack replacement) := by
  rw [recordStacks_eq_liftStacks]
  rw [← TM2Subroutine.liftStacks_update_inner]
  exact
    (recordStacks_eq_liftStacks
      input boundaryReverse boundaryScratch
      fieldReverse outputReverse output
      (Function.update innerStacks
        stack replacement)).symm

/-! ## Unchanged-field token steps -/

/-- One outer payload token `0b` is copied into the complete reverse
accumulator and leaves the caller scanning the same fixed field. -/
theorem step_copy_payload
    (field : CopyField)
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
        (cfg (.inl (.copyField field))
          outerState
          (false :: bit :: input)
          boundaryReverse boundaryScratch
          fieldReverse outputReverse output
          innerState innerStacks) =
      some
        (cfg (.inl (.copyField field))
          { outerState with buffer := some bit }
          input boundaryReverse boundaryScratch
          fieldReverse
          (bit :: false :: outputReverse)
          output innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram,
    copyFieldStatement, storeOuter,
    recordStacks]
  rw [recordStacks_update_input,
    recordStacks_update_outputReverse,
    recordStacks_update_input,
    recordStacks_update_outputReverse]
  rfl

/-- The canonical outer separator `10` is copied and advances to the phase
fixed by the field-routing table. -/
theorem step_copy_separator
    (field : CopyField)
    (outerState : OuterState)
    (input boundaryReverse boundaryScratch
      fieldReverse outputReverse output :
      List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg (.inl (.copyField field))
          outerState
          (true :: false :: input)
          boundaryReverse boundaryScratch
          fieldReverse outputReverse output
          innerState innerStacks) =
      some
        (cfg (.inl (afterCopy field))
          { outerState with buffer := some false }
          input boundaryReverse boundaryScratch
          fieldReverse
          (false :: true :: outputReverse)
          output innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram,
    copyFieldStatement, storeOuter,
    recordStacks]
  rw [recordStacks_update_input,
    recordStacks_update_outputReverse,
    recordStacks_update_input,
    recordStacks_update_outputReverse]
  rfl

/-! ## Complete unchanged-field runs -/

/-- Copy every payload token and the final separator of one opaque outer
field.  The exact cost is one transition per two-bit token. -/
def copyField_evalsInTime
    (field : CopyField)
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
      (cfg (.inl (.copyField field))
        outerState
        ((framedListPayload bits ++
          [true, false]) ++ input)
        boundaryReverse boundaryScratch
        fieldReverse outputReverse output
        innerState innerStacks)
      (some
        (cfg (.inl (afterCopy field))
          { outerState with buffer := some false }
          input boundaryReverse boundaryScratch
          fieldReverse
          ((framedListPayload bits ++
              [true, false]).reverse ++
            outputReverse)
          output innerState innerStacks))
      (bits.length + 1) := by
  induction bits generalizing
      outerState outputReverse with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_copy_separator field outerState
            input boundaryReverse boundaryScratch
            fieldReverse outputReverse output
            innerState innerStacks))
  | cons bit bits induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg (.inl (.copyField field))
              outerState
              ((framedListPayload (bit :: bits) ++
                [true, false]) ++ input)
              boundaryReverse boundaryScratch
              fieldReverse outputReverse output
              innerState innerStacks)
            (some
              (cfg (.inl (.copyField field))
                { outerState with buffer := some bit }
                ((framedListPayload bits ++
                  [true, false]) ++ input)
                boundaryReverse boundaryScratch
                fieldReverse
                (bit :: false :: outputReverse)
                output innerState innerStacks))
            1 :=
        evalsToInTime_one machine.step
          (by
            simpa [framedListPayload,
              List.append_assoc] using
              (step_copy_payload field outerState bit
                ((framedListPayload bits ++
                  [true, false]) ++ input)
                boundaryReverse boundaryScratch
                fieldReverse outputReverse output
                innerState innerStacks))
      have tailRun :=
        induction
          { outerState with buffer := some bit }
          (bit :: false :: outputReverse)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (bits.length + 1)
          (cfg (.inl (.copyField field))
            outerState
            ((framedListPayload (bit :: bits) ++
              [true, false]) ++ input)
            boundaryReverse boundaryScratch
            fieldReverse outputReverse output
            innerState innerStacks)
          (cfg (.inl (.copyField field))
            { outerState with buffer := some bit }
            ((framedListPayload bits ++
              [true, false]) ++ input)
            boundaryReverse boundaryScratch
            fieldReverse
            (bit :: false :: outputReverse)
            output innerState innerStacks)
          (some
            (cfg (.inl (afterCopy field))
              { outerState with buffer := some false }
              input boundaryReverse boundaryScratch
              fieldReverse
              ((framedListPayload (bit :: bits) ++
                  [true, false]).reverse ++
                outputReverse)
              output innerState innerStacks))
          firstStep
          (by
            simpa [List.reverse_cons,
              List.reverse_append,
              List.append_assoc] using tailRun)
      simpa [Nat.add_assoc] using complete

/-- Specialisation of `copyField_evalsInTime` to one canonical record-row
frame. -/
def copyCanonicalField_evalsInTime
    (field : CopyField)
    (outerState : OuterState)
    (row : List (List Bool))
    (input boundaryReverse boundaryScratch
      fieldReverse outputReverse output :
      List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl (.copyField field))
        outerState
        (RecordWords.fieldFrame row ++ input)
        boundaryReverse boundaryScratch
        fieldReverse outputReverse output
        innerState innerStacks)
      (some
        (cfg (.inl (afterCopy field))
          { outerState with buffer := some false }
          input boundaryReverse boundaryScratch
          fieldReverse
          ((RecordWords.fieldFrame row).reverse ++
            outputReverse)
          output innerState innerStacks))
      (RecordWords.rowEncoding.size row + 1) := by
  simpa [RecordWords.fieldFrame,
    framedListElement, BitEncoding.size,
    List.reverse_append, List.append_assoc] using
    copyField_evalsInTime field outerState
      (RecordWords.rowEncoding.encode row)
      input boundaryReverse boundaryScratch
      fieldReverse outputReverse output
      innerState innerStacks

end

end Undec.Core.Holant.Complexity.TM2BinaryBoundaryRecord
