module

public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.FixedPrefixRun
public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.Finish

/-!
# Complete exact disjoint-union router run

This is the semantic composition layer for the complete two-record
router.  Its proof has three independently audited phases:

1. parse the public pair and produce the target's eight fixed fields;
2. offset and append the port table; and
3. clear all retained private storage and emit the standard halted output.

No asymptotic inequality occurs here.  The theorem records the exact sum
of the phase costs and identifies the final bitstring with the canonical
encoding of raw-word disjoint union.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord

open Turing

noncomputable section

/-- Literal word accumulated by the fixed-prefix and port-table phases. -/
def outputWord
    (first second : RecordWords) : List Bool :=
  fixedPrefixOutput first second ++
    portOutputTail first second

/-- The phase-level output is exactly the canonical encoding of the
semantic raw-word disjoint union. -/
theorem outputWord_eq_target
    (first second : RecordWords) :
    outputWord first second =
      TM2BinaryShapeRecord.RecordWords.bitEncoding.encode
        (RecordWords.disjointUnion
          (first, second)) := by
  simpa [outputWord,
    fixedPrefixOutput_eq_target,
    portOutputTail, portOutputTable] using
      (RecordWords.disjointUnion_encode_eq
        first second).symm

/-- Exact cost of the complete public router run. -/
def runTime
    (first second : RecordWords) : ℕ :=
  fixedPrefixTime first second +
    portFieldTime first second +
    finishTime first
      (outputWord first second).reverse

/-- Complete run with the phase-level output word left visible. -/
def runToOutput_evalsInTime
    (first second : RecordWords) :
    StateTransition.EvalsToInTime
      machine.step
      (Turing.initList machine
        (inputEncoding.encode (first, second)))
      (some
        (Turing.haltList machine
          (outputWord first second)))
      (runTime first second) := by
  have fixed :=
    fixedPrefix_evalsInTime first second
  have port :=
    portField_evalsInTime
      (initialContents [])
      initialOuterState first second
      (fixedPrefixOutput first second).reverse
  have finish :=
    finish_evalsInTime first
      (outputWord first second).reverse
  simp only [outputWord, List.reverse_append] at finish
  have firstTwo :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _ fixed port
  have complete :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _ firstTwo finish
  simpa [runTime, outputWord, List.reverse_append, Nat.add_comm,
    Nat.add_left_comm, Nat.add_assoc] using complete

/-- Complete exact run from the public pair encoding to the public
canonical encoding of raw-word disjoint union. -/
def disjointUnionWords_evalsInTime
    (first second : RecordWords) :
    StateTransition.EvalsToInTime
      machine.step
      (Turing.initList machine
        (inputEncoding.encode (first, second)))
      (some
        (Turing.haltList machine
          (TM2BinaryShapeRecord.RecordWords.bitEncoding.encode
            (RecordWords.disjointUnion
              (first, second)))))
      (runTime first second) := by
  simpa only [outputWord_eq_target] using
    (runToOutput_evalsInTime first second)

end

end Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord
