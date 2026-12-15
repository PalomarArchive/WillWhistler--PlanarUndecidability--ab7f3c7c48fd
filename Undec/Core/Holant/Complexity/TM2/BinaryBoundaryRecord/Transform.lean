module

public import Undec.Core.Holant.Complexity.TM2.BinaryBoundaryRecord.Boundary

/-!
# Changed-field unframing

Attachment and boundary-flag rows share one outer unframing pass.  This
module proves only that pass: the exact row word is placed in reverse scratch
order, the outer separator is consumed, and finite control records which
subroutine must be called.  Moving the word and invoking the selected
subroutine are separate audit layers.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryBoundaryRecord

open Turing
open Undec.Core.Holant.Complexity.TM2Run

noncomputable section

/-! ## Local changed-field transitions -/

/-- One outer payload token contributes its raw row-word bit to reverse
scratch. -/
theorem step_transform_payload
    (action : Action)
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
        (cfg (.inl (.transformField action))
          outerState (false :: bit :: input)
          boundaryReverse boundaryScratch
          fieldReverse outputReverse output
          innerState innerStacks) =
      some
        (cfg (.inl (.transformField action))
          { outerState with buffer := some bit }
          input boundaryReverse boundaryScratch
          (bit :: fieldReverse)
          outputReverse output
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, transformFieldStatement,
    storeOuter, recordStacks]
  rw [recordStacks_update_input,
    recordStacks_update_fieldReverse]
  rfl

/-- The outer separator consumes no row bit, clears the buffer, selects the
requested action, and enters its move phase. -/
theorem step_transform_separator
    (action : Action)
    (outerState : OuterState)
    (input boundaryReverse boundaryScratch
      fieldReverse outputReverse output :
      List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg (.inl (.transformField action))
          outerState (true :: false :: input)
          boundaryReverse boundaryScratch
          fieldReverse outputReverse output
          innerState innerStacks) =
      some
        (cfg (.inl (.moveField action))
          { buffer := none, action := action }
          input boundaryReverse boundaryScratch
          fieldReverse outputReverse output
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, transformFieldStatement,
    storeOuter, selectAction, recordStacks]
  rw [recordStacks_update_input]
  rfl

/-! ## Complete unframing runs -/

/-- Unframe an arbitrary opaque row word into reverse scratch, above any
pre-existing suffix. -/
def unframeField_evalsInTime
    (action : Action)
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
      (cfg (.inl (.transformField action))
        outerState
        ((framedListPayload bits ++
          [true, false]) ++ input)
        boundaryReverse boundaryScratch
        fieldReverse outputReverse output
        innerState innerStacks)
      (some
        (cfg (.inl (.moveField action))
          { buffer := none, action := action }
          input boundaryReverse boundaryScratch
          (bits.reverse ++ fieldReverse)
          outputReverse output
          innerState innerStacks))
      (bits.length + 1) := by
  induction bits generalizing outerState
      fieldReverse with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_transform_separator action
            outerState input boundaryReverse
            boundaryScratch fieldReverse
            outputReverse output innerState
            innerStacks))
  | cons bit bits induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg (.inl (.transformField action))
              outerState
              ((framedListPayload (bit :: bits) ++
                [true, false]) ++ input)
              boundaryReverse boundaryScratch
              fieldReverse outputReverse output
              innerState innerStacks)
            (some
              (cfg (.inl (.transformField action))
                { outerState with buffer := some bit }
                ((framedListPayload bits ++
                  [true, false]) ++ input)
                boundaryReverse boundaryScratch
                (bit :: fieldReverse)
                outputReverse output
                innerState innerStacks))
            1 :=
        evalsToInTime_one machine.step
          (by
            simpa [framedListPayload,
              List.append_assoc] using
              step_transform_payload action
                outerState bit
                ((framedListPayload bits ++
                  [true, false]) ++ input)
                boundaryReverse boundaryScratch
                fieldReverse outputReverse output
                innerState innerStacks)
      have tailRun :=
        induction
          { outerState with buffer := some bit }
          (bit :: fieldReverse)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (bits.length + 1)
          (cfg (.inl (.transformField action))
            outerState
            ((framedListPayload (bit :: bits) ++
              [true, false]) ++ input)
            boundaryReverse boundaryScratch
            fieldReverse outputReverse output
            innerState innerStacks)
          (cfg (.inl (.transformField action))
            { outerState with buffer := some bit }
            ((framedListPayload bits ++
              [true, false]) ++ input)
            boundaryReverse boundaryScratch
            (bit :: fieldReverse)
            outputReverse output
            innerState innerStacks)
          (some
            (cfg (.inl (.moveField action))
              { buffer := none, action := action }
              input boundaryReverse boundaryScratch
              ((bit :: bits).reverse ++ fieldReverse)
              outputReverse output
              innerState innerStacks))
          firstStep
          (by
            simpa [List.reverse_cons,
              List.append_assoc] using tailRun)
      simpa [Nat.add_assoc] using complete

/-- Canonical-row specialisation of the shared unframing pass. -/
def unframeCanonicalField_evalsInTime
    (action : Action)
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
      (cfg (.inl (.transformField action))
        outerState
        (RecordWords.fieldFrame row ++ input)
        boundaryReverse boundaryScratch
        fieldReverse outputReverse output
        innerState innerStacks)
      (some
        (cfg (.inl (.moveField action))
          { buffer := none, action := action }
          input boundaryReverse boundaryScratch
          ((RecordWords.rowEncoding.encode row).reverse ++
            fieldReverse)
          outputReverse output
          innerState innerStacks))
      (RecordWords.rowEncoding.size row + 1) := by
  simpa [RecordWords.fieldFrame,
    framedListElement, BitEncoding.size,
    List.append_assoc] using
    unframeField_evalsInTime action outerState
      (RecordWords.rowEncoding.encode row)
      input boundaryReverse boundaryScratch
      fieldReverse outputReverse output
      innerState innerStacks

end

end Undec.Core.Holant.Complexity.TM2BinaryBoundaryRecord
