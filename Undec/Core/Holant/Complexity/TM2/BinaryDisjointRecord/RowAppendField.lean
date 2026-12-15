module

public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.RowAppendCollect
public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.FirstStorage

/-!
# Complete flat-row-append round trip

This module composes preparation, the independently verified append client,
and canonical result collection.  It deliberately starts after any
field-specific preprocessing: the arity row enters directly, while shifted
attachment, pairing, and boundary rows will reuse the same theorem once
their transformed second rows have been produced.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord

open Turing

noncomputable section

/-- Caller contents at a stable flat-row-append boundary. -/
def rowAppendFieldContents
    (contents : OuterContents)
    (field : RowField)
    (first : List (List Bool))
    (input fieldReverse outputReverse : List Bool) :
    OuterContents :=
  { contents with
    input := input
    firstList :=
      Function.update contents.firstList
        (.row field)
        (RecordWords.rowEncoding.encode first).reverse
    retainScratch := []
    fieldReverse := fieldReverse
    outputReverse := outputReverse }

/-- Specialising the generic append boundary to one row of a canonically
retained first record recovers the central storage invariant exactly. -/
@[simp]
theorem rowAppendFieldContents_firstStorage
    (base : OuterContents)
    (first : RecordWords)
    (field : RowField)
    (input fieldReverse outputReverse : List Bool) :
    rowAppendFieldContents
        (FirstStorage.contents base first [] [] [])
        field (FirstStorage.row first field)
        input fieldReverse outputReverse =
      FirstStorage.contents base first
        input fieldReverse outputReverse := by
  unfold rowAppendFieldContents FirstStorage.contents
  change
    { base with
        input := input
        firstComponentReverse := []
        firstComponent := []
        firstScalar := FirstStorage.scalarStacks first
        firstList :=
          Function.update
            (FirstStorage.listStacks first)
            (.row field)
            (FirstStorage.listWord
              first (.row field)).reverse
        retainScratch := []
        fieldReverse := fieldReverse
        outputReverse := outputReverse } =
      _
  rw [FirstStorage.listStacks_update]

/-- Exact transition budget after field-specific preprocessing has
produced the second semantic row. -/
def rowAppendRoundTripTime
    (first second : List (List Bool)) : ℕ :=
  ((RecordWords.rowEncoding.encode second).length +
    2 * (RecordWords.rowEncoding.encode first).length +
    4) +
    (rowAppendWitness.time.eval
      (rowAppendInputBits (first, second)).length + 1) +
    ((RecordWords.rowEncoding.encode
      (first ++ second)).length + 2)

/-- Prepare, run, and collect one flat-row append.  The retained first row
is unchanged and all client/scratch stacks are empty at both boundaries. -/
def rowAppendRoundTrip_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (field : RowField)
    (first second : List (List Bool))
    (input outputReverse : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl (.moveField (.appendRow field)))
        outerState
        (rowAppendFieldContents contents field first
          input
          (RecordWords.rowEncoding.encode second).reverse
          outputReverse)
        inner.initialState emptyInnerStacks)
      (some
        (cfg (.inl (afterRowAppend field))
          initialOuterState
          (rowAppendFieldContents contents field first
            input []
            ((RecordWords.fieldFrame
                (first ++ second)).reverse ++
              outputReverse))
          inner.initialState emptyInnerStacks))
      (rowAppendRoundTripTime first second) := by
  have prepare :=
    prepareRowAppend_evalsInTime
      { contents with
        input := input
        outputReverse := outputReverse }
      outerState field first second
  have call :=
    rowAppendCall_evalsInTime
      { buffer := none,
        action := .appendRow field }
      (rowAppendFieldContents contents field first
        input [] outputReverse)
      (first, second)
  have collect :=
    dispatchCollectRowAppend_evalsInTime
      (rowAppendFieldContents contents field first
        input [] outputReverse)
      { buffer := none,
        action := .appendRow field }
      field
      (rowAppendReturned (first, second)).var
      first second outputReverse
  have firstTwo :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      prepare
      call
  have complete :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      firstTwo
      collect
  simpa [rowAppendRoundTripTime,
    rowAppendFieldContents, Nat.add_comm,
    Nat.add_left_comm, Nat.add_assoc] using complete

end

end Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord
