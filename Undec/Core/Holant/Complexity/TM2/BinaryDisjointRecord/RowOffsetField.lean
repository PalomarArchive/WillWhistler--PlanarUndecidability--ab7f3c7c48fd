module

public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.RowOffsetCollect
public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.FirstStorage

/-!
# Complete flat-row-offset round trip

This module composes preparation, the independently verified offset client,
and collection of the transformed row back into caller storage.  It stops
at the corresponding flat-row append action, so the same theorem serves
both pairing and boundary-flag fields.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord

open Turing

noncomputable section

/-- Caller contents at a stable flat-row-offset boundary. -/
def rowOffsetFieldContents
    (contents : OuterContents)
    (offset : List Bool)
    (input fieldReverse outputReverse : List Bool) :
    OuterContents :=
  { contents with
    input := input
    firstScalar :=
      Function.update contents.firstScalar
        .flagCount offset.reverse
    retainScratch := []
    fieldReverse := fieldReverse
    outputReverse := outputReverse }

/-- Canonical first-record storage is stable under reinstating its retained
flag-count word. -/
@[simp]
theorem rowOffsetFieldContents_firstStorage
    (base : OuterContents)
    (first : RecordWords)
    (input fieldReverse outputReverse : List Bool) :
    rowOffsetFieldContents
        (FirstStorage.contents base first [] [] [])
        first.flagCount
        input fieldReverse outputReverse =
      FirstStorage.contents base first
        input fieldReverse outputReverse := by
  unfold rowOffsetFieldContents FirstStorage.contents
  change
    { base with
        input := input
        firstComponentReverse := []
        firstComponent := []
        firstScalar :=
          Function.update
            (FirstStorage.scalarStacks first)
            .flagCount
            (FirstStorage.scalarWord
              first .flagCount).reverse
        firstList := FirstStorage.listStacks first
        retainScratch := []
        fieldReverse := fieldReverse
        outputReverse := outputReverse } =
      _
  rw [FirstStorage.scalarStacks_update]

/-- Exact transition budget after parsing has exposed the second row. -/
def rowOffsetRoundTripTime
    (offset : List Bool)
    (row : List (List Bool)) : ℕ :=
  ((RecordWords.rowEncoding.encode row).length +
    2 * offset.length + 4) +
    (rowOffsetWitness.time.eval
      (rowOffsetInputBits (offset, row)).length + 2) +
    ((RecordWords.rowEncoding.encode
      (TM2BinaryAdditionRow.addOffsetWords
        (offset, row))).length + 2)

/-- Prepare, run, and collect one flat-row offset.  The retained offset is
unchanged and the transformed row is left in reverse encoded form for the
append phase. -/
def rowOffsetRoundTrip_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (field : OffsetRowField)
    (offset : List Bool)
    (row : List (List Bool))
    (input outputReverse : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl (.moveField (.offsetRow field)))
        outerState
        (rowOffsetFieldContents contents offset
          input
          (RecordWords.rowEncoding.encode row).reverse
          outputReverse)
        inner.initialState emptyInnerStacks)
      (some
        (cfg
          (.inl
            (.moveField
              (.appendRow
                (offsetRowTarget field))))
          initialOuterState
          (rowOffsetFieldContents contents offset
            input
            (RecordWords.rowEncoding.encode
              (TM2BinaryAdditionRow.addOffsetWords
                (offset, row))).reverse
            outputReverse)
          inner.initialState emptyInnerStacks))
      (rowOffsetRoundTripTime offset row) := by
  have prepare :=
    prepareRowOffset_evalsInTime
      { contents with
        input := input
        outputReverse := outputReverse }
      outerState field offset row
  have call :=
    rowOffsetCall_evalsInTime
      { buffer := none,
        action := .offsetRow field }
      (rowOffsetFieldContents contents offset
        input [] outputReverse)
      (offset, row)
  have collect :=
    dispatchCollectRowOffset_evalsInTime
      (rowOffsetFieldContents contents offset
        input [] outputReverse)
      { buffer := none,
        action := .offsetRow field }
      field
      (rowOffsetReturned (offset, row)).var
      offset row []
  have firstTwo :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      prepare
      call
  have complete :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      firstTwo
      collect
  simpa [rowOffsetRoundTripTime,
    rowOffsetFieldContents, Nat.add_comm,
    Nat.add_left_comm, Nat.add_assoc] using complete

end

end Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord
