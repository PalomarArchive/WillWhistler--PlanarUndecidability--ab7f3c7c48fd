module

public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.Local

/-!
# Second-record row and port parsing for disjoint union

This module proves the exact representation-level scans which feed the
non-scalar router actions. Fixed rows are unframed by one outer level and
retained as complete row-encoding words in reverse. The variable port tail
is retained byte-for-byte.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord

open Turing
open Undec.Core.Holant.Complexity.TM2Run

noncomputable section

/-- Unframe one fixed second-record row into the common reverse work stack. -/
def secondRow_evalsInTime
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
      (cfg (.inl (.readSecondRow field))
        outerState
        { contents with
          input :=
            (framedListPayload bits ++
              [true, false]) ++ input
          fieldReverse := stored }
        innerState innerStacks)
      (some
        (cfg (.inl (afterSecondRowRead field))
          { outerState with buffer := some false }
          { contents with
            input := input
            fieldReverse :=
              bits.reverse ++ stored }
          innerState innerStacks))
      (bits.length + 1) := by
  induction bits generalizing
      outerState stored with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_secondRow_separator
            { contents with fieldReverse := stored }
            outerState field input innerState innerStacks))
  | cons bit bits induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_secondRow_payload contents
            outerState field bit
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

/-- Canonical-row specialisation of the opaque second-row scan. -/
def secondCanonicalRow_evalsInTime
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
      (cfg (.inl (.readSecondRow field))
        outerState
        { contents with
          input := RecordWords.fieldFrame row ++ input
          fieldReverse := stored }
        innerState innerStacks)
      (some
        (cfg (.inl (afterSecondRowRead field))
          { outerState with buffer := some false }
          { contents with
            input := input
            fieldReverse :=
              (RecordWords.rowEncoding.encode row).reverse
                ++ stored }
          innerState innerStacks))
      (RecordWords.rowEncoding.size row + 1) := by
  simpa [RecordWords.fieldFrame,
    framedListElement, BitEncoding.size] using
    secondRow_evalsInTime
      contents outerState field
      (RecordWords.rowEncoding.encode row)
      input stored innerState innerStacks

/-- Retain the complete second-record port-table word byte-for-byte. -/
def secondPort_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (bits stored : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .readSecondPort)
        outerState
        { contents with
          input := bits
          fieldReverse := stored }
        innerState innerStacks)
      (some
        (cfg (.inl (.moveField .offsetTable))
          { outerState with buffer := none }
          { contents with
            input := []
            fieldReverse := bits.reverse ++ stored }
          innerState innerStacks))
      (bits.length + 1) := by
  induction bits generalizing
      outerState stored with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_secondPort_nil
            { contents with fieldReverse := stored }
            outerState innerState innerStacks))
  | cons bit bits induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_secondPort_cons contents
            outerState bit bits stored
            innerState innerStacks)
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
