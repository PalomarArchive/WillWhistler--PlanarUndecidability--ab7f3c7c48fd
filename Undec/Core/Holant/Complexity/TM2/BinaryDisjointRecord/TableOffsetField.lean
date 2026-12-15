module

public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.TableOffsetCollect
public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.FirstStorage

/-!
# Complete port-table-offset round trip

This module composes preparation, the independently verified nested table
offset client, and collection of its transformed table for the final append
phase.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord

open Turing

noncomputable section

def tableOffsetFieldContents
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

@[simp]
theorem tableOffsetFieldContents_firstStorage
    (base : OuterContents)
    (first : RecordWords)
    (input fieldReverse outputReverse : List Bool) :
    tableOffsetFieldContents
        (FirstStorage.contents base first [] [] [])
        first.flagCount
        input fieldReverse outputReverse =
      FirstStorage.contents base first
        input fieldReverse outputReverse := by
  unfold tableOffsetFieldContents FirstStorage.contents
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

def tableOffsetRoundTripTime
    (offset : List Bool)
    (table : List (List (List Bool))) : ℕ :=
  (((listBitEncoding
      RecordWords.rowEncoding).encode table).length +
    2 * offset.length + 4) +
    (tableOffsetWitness.time.eval
      (tableOffsetInputBits (offset, table)).length + 1) +
    (((listBitEncoding
      RecordWords.rowEncoding).encode
        (TM2BinaryAdditionTable.addOffsetTableWords
          (offset, table))).length + 2)

def tableOffsetRoundTrip_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (offset : List Bool)
    (table : List (List (List Bool)))
    (input outputReverse : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl (.moveField .offsetTable))
        outerState
        (tableOffsetFieldContents contents offset
          input
          ((listBitEncoding
            RecordWords.rowEncoding).encode table).reverse
          outputReverse)
        inner.initialState emptyInnerStacks)
      (some
        (cfg
          (.inl (.moveField .appendTable))
          initialOuterState
          (tableOffsetFieldContents contents offset
            input
            ((listBitEncoding
              RecordWords.rowEncoding).encode
                (TM2BinaryAdditionTable.addOffsetTableWords
                  (offset, table))).reverse
            outputReverse)
          inner.initialState emptyInnerStacks))
      (tableOffsetRoundTripTime offset table) := by
  have prepare :=
    prepareTableOffset_evalsInTime
      { contents with
        input := input
        outputReverse := outputReverse }
      outerState offset table
  have call :=
    tableOffsetCall_evalsInTime
      { buffer := none, action := .offsetTable }
      (tableOffsetFieldContents contents offset
        input [] outputReverse)
      (offset, table)
  have collect :=
    dispatchCollectTableOffset_evalsInTime
      (tableOffsetFieldContents contents offset
        input [] outputReverse)
      { buffer := none, action := .offsetTable }
      (tableOffsetReturned (offset, table)).var
      offset table []
  have firstTwo :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      prepare
      call
  have complete :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      firstTwo
      collect
  simpa [tableOffsetRoundTripTime,
    tableOffsetFieldContents,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

end

end Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord
