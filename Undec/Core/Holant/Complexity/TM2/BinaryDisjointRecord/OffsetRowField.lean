module

public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.SecondRow
public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.RowOffsetField
public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.RowAppendField

/-!
# Complete offset-row fields for disjoint union

Pairing and boundary-flag rows share one pipeline:

1. unframe the second row;
2. add the retained first flag-count offset;
3. collect the transformed encoded row;
4. append it to the retained first row; and
5. emit the literal canonical output field.

The theorem is indexed by the two-field offset vocabulary, so each concrete
field can be audited by direct specialisation.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord

open Turing

noncomputable section

@[simp]
theorem afterSecondRowRead_offsetRowTarget
    (field : OffsetRowField) :
    afterSecondRowRead (offsetRowTarget field) =
      .moveField (.offsetRow field) := by
  cases field <;> rfl

/-- Exact transition budget of one complete offset-row field. -/
def offsetRowFieldTime
    (first second : RecordWords)
    (field : OffsetRowField) : ℕ :=
  (RecordWords.rowEncoding.size
      (FirstStorage.row second
        (offsetRowTarget field)) + 1) +
    rowOffsetRoundTripTime
      first.flagCount
      (FirstStorage.row second
        (offsetRowTarget field)) +
    rowAppendRoundTripTime
      (FirstStorage.row first
        (offsetRowTarget field))
      (TM2BinaryAdditionRow.addOffsetWords
        (first.flagCount,
          FirstStorage.row second
            (offsetRowTarget field)))

/-- Run one complete pairing or boundary-flag field while preserving the
entire retained-first-record invariant. -/
def offsetRowField_evalsInTime
    (base : OuterContents)
    (outerState : OuterState)
    (first second : RecordWords)
    (field : OffsetRowField)
    (remaining outputReverse : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl
          (.readSecondRow
            (offsetRowTarget field)))
        outerState
        (FirstStorage.contents base first
          (RecordWords.fieldFrame
              (FirstStorage.row second
                (offsetRowTarget field)) ++
            remaining)
          [] outputReverse)
        inner.initialState emptyInnerStacks)
      (some
        (cfg
          (.inl
            (afterRowAppend
              (offsetRowTarget field)))
          initialOuterState
          (FirstStorage.contents base first
            remaining []
            ((RecordWords.fieldFrame
                (FirstStorage.row first
                    (offsetRowTarget field) ++
                  TM2BinaryAdditionRow.addOffsetWords
                    (first.flagCount,
                      FirstStorage.row second
                        (offsetRowTarget field)))).reverse ++
              outputReverse))
          inner.initialState emptyInnerStacks))
      (offsetRowFieldTime first second field) := by
  have parse :=
    secondCanonicalRow_evalsInTime
      (FirstStorage.contents base first
        remaining [] outputReverse)
      outerState (offsetRowTarget field)
      (FirstStorage.row second
        (offsetRowTarget field))
      remaining [] inner.initialState
      emptyInnerStacks
  have offset :=
    rowOffsetRoundTrip_evalsInTime
      (FirstStorage.contents base first [] [] [])
      { outerState with buffer := some false }
      field first.flagCount
      (FirstStorage.row second
        (offsetRowTarget field))
      remaining outputReverse
  simp only [
    rowOffsetFieldContents_firstStorage] at offset
  have append :=
    rowAppendRoundTrip_evalsInTime
      (FirstStorage.contents base first [] [] [])
      initialOuterState
      (offsetRowTarget field)
      (FirstStorage.row first
        (offsetRowTarget field))
      (TM2BinaryAdditionRow.addOffsetWords
        (first.flagCount,
          FirstStorage.row second
            (offsetRowTarget field)))
      remaining outputReverse
  simp only [
    rowAppendFieldContents_firstStorage] at append
  simp only [afterSecondRowRead_offsetRowTarget, FirstStorage.contents,
    List.append_nil] at parse offset append
  have firstTwo :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      parse
      offset
  have complete :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      firstTwo
      append
  simpa [offsetRowFieldTime,
    FirstStorage.contents,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

end

end Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord
