module

public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.SecondRow
public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.RowAppendField

/-!
# Complete arity-row pipeline for disjoint union

The arity row is the direct, unshifted flat-row case.  This module composes
its canonical second-field parser with the reusable row-append round trip.
It therefore provides the first complete non-scalar field proof while
leaving all offset and attachment-specific transformations outside the
audit slice.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord

open Turing

noncomputable section

/-- Exact transition budget of the complete arity field. -/
def arityFieldTime
    (first second : RecordWords) : ℕ :=
  (RecordWords.rowEncoding.size second.arity + 1) +
    rowAppendRoundTripTime first.arity second.arity

/-- Parse, append, and collect the arity rows of two records.  The complete
retained-first-record invariant is unchanged at the next field boundary. -/
def arityField_evalsInTime
    (base : OuterContents)
    (outerState : OuterState)
    (first second : RecordWords)
    (remaining outputReverse : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl (.readSecondRow .arity))
        outerState
        (FirstStorage.contents base first
          (RecordWords.fieldFrame second.arity ++
            remaining)
          [] outputReverse)
        inner.initialState emptyInnerStacks)
      (some
        (cfg
          (.inl
            (.readSecondRow .boundaryFlag))
          initialOuterState
          (FirstStorage.contents base first
            remaining []
            ((RecordWords.fieldFrame
                (first.arity ++
                  second.arity)).reverse ++
              outputReverse))
          inner.initialState emptyInnerStacks))
      (arityFieldTime first second) := by
  have parse :=
    secondCanonicalRow_evalsInTime
      (FirstStorage.contents base first
        remaining [] outputReverse)
      outerState .arity second.arity
      remaining [] inner.initialState
      emptyInnerStacks
  have append :=
    rowAppendRoundTrip_evalsInTime
      (FirstStorage.contents base first [] [] [])
      { outerState with buffer := some false }
      .arity (FirstStorage.row first .arity)
      second.arity
      remaining outputReverse
  simp only [
    rowAppendFieldContents_firstStorage] at append
  simp only [afterSecondRowRead, FirstStorage.contents, FirstStorage.row,
    List.append_nil] at parse append
  have complete :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      parse
      append
  simpa [arityFieldTime, afterRowAppend,
    FirstStorage.contents, FirstStorage.row,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

end

end Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord
