module

public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.ScalarCollect

/-!
# Complete scalar-field pipeline for disjoint union

This module composes the four separately auditable phases used by every
singleton scalar field:

1. parse the second record's canonical field;
2. prepare the retained-first/second product input;
3. run the independently proved binary-addition client; and
4. dispatch and collect its canonical singleton-field result.

The theorem below is representation-level and exact in both endpoints and
transition count.  It is the unit that the whole-record proof will invoke
four times.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord

open Turing

noncomputable section

/-- Caller contents at a named scalar-pipeline boundary. -/
def scalarFieldContents
    (contents : OuterContents)
    (field : ScalarField)
    (first input fieldReverse outputReverse :
      List Bool) :
    OuterContents :=
  { contents with
    input := input
    firstScalar :=
      Function.update contents.firstScalar
        field first.reverse
    retainScratch := []
    fieldReverse := fieldReverse
    outputReverse := outputReverse }

/-- Exact transition budget of one complete scalar field, including the
selected client's own audited running-time polynomial. -/
def scalarFieldTime
    (first second : List Bool) : ℕ :=
  (2 * second.length + 5) +
    (second.length + 2 * first.length + 4) +
    (scalarWitness.time.eval
      (scalarInputBits (first, second)).length + 3) +
    ((TM2BinaryAddition.sumWords false
      (first, second)).length + 2)

/-- Run one complete scalar field from its canonical second-record frame
to the canonical output frame. The retained first word is unchanged and
all client/scratch stacks are empty at both public field boundaries. -/
def scalarField_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (field : ScalarField)
    (first second remaining outputReverse :
      List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl (.readSecondScalar field .token))
        outerState
        (scalarFieldContents contents field first
          (RecordWords.fieldFrame [second] ++
            remaining)
          [] outputReverse)
        inner.initialState emptyInnerStacks)
      (some
        (cfg (.inl (afterScalarCollect field))
          initialOuterState
          (scalarFieldContents contents field first
            remaining []
            ((RecordWords.fieldFrame
                [TM2BinaryAddition.sumWords false
                  (first, second)]).reverse ++
              outputReverse))
          inner.initialState emptyInnerStacks))
      (scalarFieldTime first second) := by
  have parse :=
    secondScalarField_evalsInTime
      (scalarFieldContents contents field first
        remaining [] outputReverse)
      outerState field second remaining []
      inner.initialState emptyInnerStacks
  have prepare :=
    prepareScalar_evalsInTime
      { contents with
        input := remaining
        outputReverse := outputReverse }
      { outerState with buffer := some false }
      field first second
  have call :=
    scalarCall_evalsInTime
      { buffer := none, action := .sum field }
      (scalarFieldContents contents field first
        remaining [] outputReverse)
      (first, second)
  have collect :=
    dispatchCollectScalar_evalsInTime
      (scalarFieldContents contents field first
        remaining [] outputReverse)
      { buffer := none, action := .sum field }
      field (scalarReturned (first, second)).var
      (TM2BinaryAddition.sumWords false
        (first, second))
      outputReverse
  simp only [scalarFieldContents, List.append_nil] at parse prepare call collect
  have firstTwo :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      parse
      prepare
  have firstThree :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      firstTwo
      call
  have complete :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      firstThree
      collect
  simpa [scalarFieldContents,
    scalarFieldTime, Nat.add_comm,
    Nat.add_left_comm, Nat.add_assoc] using complete

end

end Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord
