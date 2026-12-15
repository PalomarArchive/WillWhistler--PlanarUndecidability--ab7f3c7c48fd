module

public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.PrefixRun
public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.FixedRowSequence

/-!
# Audited public eight-field prefix run

This module joins the public product/first-record/scalar prefix with all
four fixed-row pipelines.  The machine starts at the genuine public input
and stops at the untouched second port-table tail; the reverse output stack
is exactly the target record's complete eight-field prefix.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord

open Turing

noncomputable section

def fixedPrefixOutput
    (first second : RecordWords) : List Bool :=
  scalarSumPrefix first second ++
    fixedRowOutputPrefix first second

/-- The accumulated eight fields are definitionally the target neutral
record's fixed prefix. -/
theorem fixedPrefixOutput_eq_target
    (first second : RecordWords) :
    fixedPrefixOutput first second =
      RecordWords.fixedPrefix
        (RecordWords.disjointUnion
          (first, second)) := by
  rw [RecordWords.disjointUnion_fixedPrefix]
  simp [fixedPrefixOutput,
    scalarSumPrefix, scalarSumFrame,
    scalarSumWord, FirstStorage.scalarWord,
    fixedRowOutputPrefix,
    attachmentOutputRow, pairingOutputRow,
    arityOutputRow, boundaryFlagOutputRow,
    List.append_assoc]

def fixedPrefixTime
    (first second : RecordWords) : ℕ :=
  prefixTime first second +
    fixedRowSequenceTime first second

/-- Run from the canonical public pair input through all eight fixed output
fields, stopping before the port-table phase. -/
def fixedPrefix_evalsInTime
    (first second : RecordWords) :
    StateTransition.EvalsToInTime
      machine.step
      (Turing.initList machine
        (inputEncoding.encode (first, second)))
      (some
        (cfg (.inl .readSecondPort)
          initialOuterState
          (FirstStorage.contents
            (initialContents [])
            first
            (RecordWords.tailEncoding second)
            []
            (fixedPrefixOutput
              first second).reverse)
          inner.initialState emptyInnerStacks))
      (fixedPrefixTime first second) := by
  have prefixRun :=
    prefix_evalsInTime first second
  have rows :=
    fixedRowSequence_evalsInTime
      (initialContents [])
      initialOuterState first second
      (scalarSumPrefix first second).reverse
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (prefixTime first second)
      (fixedRowSequenceTime first second)
      _ _ _ prefixRun rows
  simpa [fixedPrefixTime, fixedPrefixOutput,
    List.reverse_append,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

end

end Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord
