module

public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.FirstSequence
public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.ScalarSequence

/-!
# Audited public prefix run for disjoint union

This module joins the two largest completed router blocks:

* public product parsing and complete first-record retention; and
* all four second-record scalar additions.

Its theorem starts at the genuine public `initList` configuration and stops
at the attachment row with every private invariant explicit.  Later row and
table phases extend this endpoint without reopening either prefix proof.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord

open Turing

noncomputable section

/-- Exact budget of the completed public prefix. -/
def prefixTime
    (first second : RecordWords) : ℕ :=
  publicFirstTime first +
    scalarSequenceTime first second

/-- Run from the canonical public pair input through all four scalar output
fields. -/
def prefix_evalsInTime
    (first second : RecordWords) :
    StateTransition.EvalsToInTime
      machine.step
      (Turing.initList machine
        (inputEncoding.encode (first, second)))
      (some
        (cfg (.inl (.readSecondRow .attach))
          initialOuterState
          (FirstStorage.contents
            (initialContents [])
            first
            (FirstStorage.rowTableSuffix second)
            []
            (scalarSumPrefix first second).reverse)
          inner.initialState emptyInnerStacks))
      (prefixTime first second) := by
  have retain :=
    standardPublicFirst_evalsInTime first second
  have scalars :=
    scalarSequence_evalsInTime
      (initialContents [])
      initialOuterState first second []
  simp only [List.append_nil] at scalars
  have complete :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _ retain
      scalars
  simpa [prefixTime, Nat.add_comm,
    Nat.add_left_comm, Nat.add_assoc] using complete

end

end Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord
