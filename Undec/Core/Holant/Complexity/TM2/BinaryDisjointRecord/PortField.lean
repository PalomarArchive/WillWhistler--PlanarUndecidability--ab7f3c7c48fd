module

public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.SecondRow
public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.TableOffsetField
public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.TableAppendField

/-!
# Complete port-table pipeline for disjoint union

This module consumes the untouched second port tail, applies the retained
first flag offset through the nested table client, appends the retained
first table, and copies the complete resulting record tail directly into
the reverse public output accumulator.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord

open Turing

noncomputable section

def portOutputTable
    (first second : RecordWords) :
    List (List (List Bool)) :=
  first.portFlag ++
    TM2BinaryAdditionTable.addOffsetTableWords
      (first.flagCount, second.portFlag)

def portOutputTail
    (first second : RecordWords) : List Bool :=
  (listBitEncoding RecordWords.rowEncoding).encode
    (portOutputTable first second)

def portFieldTime
    (first second : RecordWords) : ℕ :=
  (RecordWords.tailEncoding second).length + 1 +
    tableOffsetRoundTripTime
      first.flagCount second.portFlag +
    tableAppendRoundTripTime
      first.portFlag
      (TM2BinaryAdditionTable.addOffsetTableWords
        (first.flagCount, second.portFlag))

def portField_evalsInTime
    (base : OuterContents)
    (outerState : OuterState)
    (first second : RecordWords)
    (outputReverse : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .readSecondPort)
        outerState
        (FirstStorage.contents base first
          (RecordWords.tailEncoding second)
          [] outputReverse)
        inner.initialState emptyInnerStacks)
      (some
        (cfg
          (.inl
            (.clearFirstScalar .flagCount))
          initialOuterState
          (FirstStorage.contents base first
            [] []
            ((portOutputTail
                first second).reverse ++
              outputReverse))
          inner.initialState emptyInnerStacks))
      (portFieldTime first second) := by
  have parse :=
    secondPort_evalsInTime
      (FirstStorage.contents base first
        [] [] outputReverse)
      outerState
      (RecordWords.tailEncoding second) []
      inner.initialState emptyInnerStacks
  have offset :=
    tableOffsetRoundTrip_evalsInTime
      (FirstStorage.contents base first [] [] [])
      { outerState with buffer := none }
      first.flagCount second.portFlag
      [] outputReverse
  simp only [
    tableOffsetFieldContents_firstStorage] at offset
  have append :=
    tableAppendRoundTrip_evalsInTime
      (FirstStorage.contents base first [] [] [])
      initialOuterState first.portFlag
      (TM2BinaryAdditionTable.addOffsetTableWords
        (first.flagCount, second.portFlag))
      [] outputReverse
  simp only [
    tableAppendFieldContents_firstStorage] at append
  simp only [RecordWords.tailEncoding, FirstStorage.contents,
    List.append_nil] at parse offset append
  have firstTwo :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      parse
      offset
  have complete :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      firstTwo
      append
  simpa [portFieldTime, RecordWords.tailEncoding, portOutputTail,
    portOutputTable, FirstStorage.contents,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

end

end Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord
