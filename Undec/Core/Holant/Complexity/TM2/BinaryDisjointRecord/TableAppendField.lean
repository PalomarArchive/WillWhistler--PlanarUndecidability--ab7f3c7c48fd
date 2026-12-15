module

public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.TableAppendCollect
public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.FirstStorage

/-!
# Complete port-table-append round trip

This module composes table preparation, the independently verified opaque
append client, and direct collection of the complete output tail.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord

open Turing

noncomputable section

def tableAppendFieldContents
    (contents : OuterContents)
    (first : List (List (List Bool)))
    (input fieldReverse outputReverse : List Bool) :
    OuterContents :=
  { contents with
    input := input
    firstList :=
      Function.update contents.firstList
        .portFlag
        ((listBitEncoding
          RecordWords.rowEncoding).encode first).reverse
    retainScratch := []
    fieldReverse := fieldReverse
    outputReverse := outputReverse }

@[simp]
theorem tableAppendFieldContents_firstStorage
    (base : OuterContents)
    (first : RecordWords)
    (input fieldReverse outputReverse : List Bool) :
    tableAppendFieldContents
        (FirstStorage.contents base first [] [] [])
        first.portFlag
        input fieldReverse outputReverse =
      FirstStorage.contents base first
        input fieldReverse outputReverse := by
  unfold tableAppendFieldContents FirstStorage.contents
  change
    { base with
        input := input
        firstComponentReverse := []
        firstComponent := []
        firstScalar := FirstStorage.scalarStacks first
        firstList :=
          Function.update
            (FirstStorage.listStacks first)
            .portFlag
            (FirstStorage.listWord
              first .portFlag).reverse
        retainScratch := []
        fieldReverse := fieldReverse
        outputReverse := outputReverse } =
      _
  rw [FirstStorage.listStacks_update]

def tableAppendRoundTripTime
    (first second :
      List (List (List Bool))) : ℕ :=
  (((listBitEncoding
      RecordWords.rowEncoding).encode second).length +
    2 * ((listBitEncoding
      RecordWords.rowEncoding).encode first).length +
    4) +
    (tableAppendWitness.time.eval
      (tableAppendInputBits
        (first, second)).length) +
    (((listBitEncoding
      RecordWords.rowEncoding).encode
        (first ++ second)).length + 2)

def tableAppendRoundTrip_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (first second :
      List (List (List Bool)))
    (input outputReverse : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl (.moveField .appendTable))
        outerState
        (tableAppendFieldContents contents first
          input
          ((listBitEncoding
            RecordWords.rowEncoding).encode second).reverse
          outputReverse)
        inner.initialState emptyInnerStacks)
      (some
        (cfg
          (.inl
            (.clearFirstScalar .flagCount))
          initialOuterState
          (tableAppendFieldContents contents first
            input []
            (((listBitEncoding
              RecordWords.rowEncoding).encode
                (first ++ second)).reverse ++
              outputReverse))
          inner.initialState emptyInnerStacks))
      (tableAppendRoundTripTime first second) := by
  have prepare :=
    prepareTableAppend_evalsInTime
      { contents with
        input := input
        outputReverse := outputReverse }
      outerState first second
  have call :=
    tableAppendCall_evalsInTime
      { buffer := none, action := .appendTable }
      (tableAppendFieldContents contents first
        input [] outputReverse)
      (first, second)
  have collect :=
    dispatchCollectTableAppend_evalsInTime
      (tableAppendFieldContents contents first
        input [] outputReverse)
      { buffer := none, action := .appendTable }
      (tableAppendReturned (first, second)).var
      first second outputReverse
  have firstTwo :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      prepare
      call
  have complete :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      firstTwo
      collect
  simpa [tableAppendRoundTripTime,
    tableAppendFieldContents,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

end

end Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord
