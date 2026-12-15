module

public import Undec.Core.Holant.Complexity.TM2.FramedListFirstIndex.Scan

/-!
# Complete exact run for framed-list first index

This module composes the once-only target parse with the physical
first-occurrence scan.  The resulting theorem starts at the standard
public input configuration and ends at the literal standard halt with the
canonical binary value of `List.idxOf`.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2FramedListFirstIndex

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- Exact complete runtime from standard public input. -/
def firstIndexTime
    (target : List Bool)
    (values : List (List Bool)) : ℕ :=
  2 * target.length + 1 +
    firstIndexScanTime target 0 values

/-- Complete standard-machine run for raw-word first occurrence. -/
def firstIndex_evalsInTime
    (target : List Bool)
    (values : List (List Bool)) :
    StateTransition.EvalsToInTime
      machine.step
      (Turing.initList machine
        (inputEncoding.encode (target, values)))
      (some
        (Turing.haltList machine
          (outputEncoding.encode
            (firstIndexWords (target, values)))))
      (firstIndexTime target values) := by
  have parseRun :=
    parseInput_evalsInTime target values
  have scanRun :=
    list_evalsInTime target values 0 initialState
  rw [show natBitEncoding.encode 0 = [] from rfl] at scanRun
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (2 * target.length + 1)
      (firstIndexScanTime target 0 values)
      (Turing.initList machine
        (inputEncoding.encode (target, values)))
      (cfg .listToken initialState
        ((listBitEncoding bitstringEncoding).encode values)
        target.reverse [] [] [] [])
      (some
        (Turing.haltList machine
          (natBitEncoding.encode
            (0 + values.idxOf target))))
      parseRun
      scanRun
  simpa [firstIndexTime, firstIndexWords,
    outputEncoding, Nat.add_comm] using complete

end Undec.Core.Holant.Complexity.TM2FramedListFirstIndex
