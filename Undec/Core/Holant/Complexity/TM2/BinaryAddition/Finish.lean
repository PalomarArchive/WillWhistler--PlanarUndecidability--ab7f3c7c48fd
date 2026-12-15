module

public import Undec.Core.Holant.Complexity.TM2.BinaryAddition.Build

/-!
# Binary-addition output finalisation

This module proves exact runs for restoring the accumulated sum word to
little-endian order.  A final carry is emitted as a new active
most-significant bit.  Without a final carry, the trim phase removes only
non-significant high zeros, including the all-zero result.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryAddition

open Turing
open Undec.Core.Holant.Complexity.TM2Run
open Undec.Core.Holant.Complexity.TM2BinaryComparison

/-- Emit every remaining most-significant-first stored bit while restoring
little-endian output order. -/
def emit_evalsInTime
    (incomingCarry : Bool)
    (state : State)
    (stored output : List Bool) :
    StateTransition.EvalsToInTime
      (machine incomingCarry).step
      (cfg incomingCarry .emit state
        [] [] [] stored output)
      (some
        (Turing.haltList
          (machine incomingCarry)
          (stored.reverse ++ output)))
      (stored.length + 1) := by
  induction stored generalizing state output with
  | nil =>
      simpa using
        (evalsToInTime_one
          (machine incomingCarry).step
          (step_emit_nil incomingCarry state output))
  | cons bit stored induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            (machine incomingCarry).step
            (cfg incomingCarry .emit state
              [] [] [] (bit :: stored) output)
            (some
              (cfg incomingCarry .emit
                (storeFirst state (some bit))
                [] [] [] stored (bit :: output)))
            1 :=
        evalsToInTime_one
          (machine incomingCarry).step
          (step_emit_cons incomingCarry
            state bit stored output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine incomingCarry).step
          1 (stored.length + 1)
          (cfg incomingCarry .emit state
            [] [] [] (bit :: stored) output)
          (cfg incomingCarry .emit
            (storeFirst state (some bit))
            [] [] [] stored (bit :: output))
          (some
            (Turing.haltList
              (machine incomingCarry)
              (stored.reverse ++ bit :: output)))
          firstStep
          (induction
            (storeFirst state (some bit))
            (bit :: output))
      convert complete using 1 <;>
        simp [List.reverse_cons,
          List.append_assoc, Nat.add_comm]

/-- Skip high zero bits, then emit the remaining canonical word. -/
def trim_evalsInTime
    (incomingCarry : Bool)
    (state : State)
    (stored output : List Bool) :
    StateTransition.EvalsToInTime
      (machine incomingCarry).step
      (cfg incomingCarry .trim state
        [] [] [] stored output)
      (some
        (Turing.haltList
          (machine incomingCarry)
          (canonicalLittleEndian stored.reverse ++
            output)))
      (stored.length + 1) := by
  induction stored generalizing state with
  | nil =>
      simpa [canonicalLittleEndian] using
        (evalsToInTime_one
          (machine incomingCarry).step
          (step_trim_nil
            incomingCarry state output))
  | cons bit stored induction =>
      cases bit with
      | false =>
          have firstStep :
              StateTransition.EvalsToInTime
                (machine incomingCarry).step
                (cfg incomingCarry .trim state
                  [] [] [] (false :: stored) output)
                (some
                  (cfg incomingCarry .trim
                    (storeFirst state (some false))
                    [] [] [] stored output))
                1 :=
            evalsToInTime_one
              (machine incomingCarry).step
              (step_trim_false incomingCarry
                state stored output)
          have complete :=
            StateTransition.EvalsToInTime.trans
              (machine incomingCarry).step
              1 (stored.length + 1)
              (cfg incomingCarry .trim state
                [] [] [] (false :: stored) output)
              (cfg incomingCarry .trim
                (storeFirst state (some false))
                [] [] [] stored output)
              (some
                (Turing.haltList
                  (machine incomingCarry)
                  (canonicalLittleEndian
                      stored.reverse ++
                    output)))
              firstStep
              (induction
                (storeFirst state (some false)))
          convert complete using 1 <;>
            simp [List.reverse_cons,
              Nat.add_comm]
      | true =>
          have firstStep :
              StateTransition.EvalsToInTime
                (machine incomingCarry).step
                (cfg incomingCarry .trim state
                  [] [] [] (true :: stored) output)
                (some
                  (cfg incomingCarry .emit
                    (storeFirst state (some true))
                    [] [] [] stored (true :: output)))
                1 :=
            evalsToInTime_one
              (machine incomingCarry).step
              (step_trim_true incomingCarry
                state stored output)
          have complete :=
            StateTransition.EvalsToInTime.trans
              (machine incomingCarry).step
              1 (stored.length + 1)
              (cfg incomingCarry .trim state
                [] [] [] (true :: stored) output)
              (cfg incomingCarry .emit
                (storeFirst state (some true))
                [] [] [] stored (true :: output))
              (some
                (Turing.haltList
                  (machine incomingCarry)
                  (stored.reverse ++ true :: output)))
              firstStep
              (emit_evalsInTime incomingCarry
                (storeFirst state (some true))
                stored (true :: output))
          convert complete using 1 <;>
            simp [List.reverse_cons,
              List.append_assoc, Nat.add_comm]

/-- Semantic terminal word selected by the final carry. -/
def finishWord
    (finalCarry : Bool)
    (digits : List Bool) : List Bool :=
  match finalCarry with
  | true => digits ++ [true]
  | false => canonicalLittleEndian digits

/-- Exact terminal-phase cost, including both exhausted-column routing
steps. -/
def finishTime
    (finalCarry : Bool)
    (digits : List Bool) : ℕ :=
  digits.length + 3 + finalCarry.toNat

/-- Route an exhausted column scan through final-carry emission or trimming
and halt. -/
def finish_evalsInTime
    (incomingCarry finalCarry : Bool)
    (digits output : List Bool) :
    StateTransition.EvalsToInTime
      (machine incomingCarry).step
      (cfg incomingCarry .columnFirst
        (columnState finalCarry)
        [] [] [] digits.reverse output)
      (some
        (Turing.haltList
          (machine incomingCarry)
          (finishWord finalCarry digits ++ output)))
      (finishTime finalCarry digits) := by
  cases finalCarry with
  | false =>
      have firstStep :
          StateTransition.EvalsToInTime
            (machine incomingCarry).step
            (cfg incomingCarry .columnFirst
              (columnState false)
              [] [] [] digits.reverse output)
            (some
              (cfg incomingCarry .columnSecond
                { borrow := false
                  first := none
                  second := none }
                [] [] [] digits.reverse output))
            1 :=
        evalsToInTime_one
          (machine incomingCarry).step
          (step_columnFirst_nil incomingCarry
            false [] [] digits.reverse output)
      have routeStep :
          StateTransition.EvalsToInTime
            (machine incomingCarry).step
            (cfg incomingCarry .columnSecond
              { borrow := false
                first := none
                second := none }
              [] [] [] digits.reverse output)
            (some
              (cfg incomingCarry .trim
                { borrow := false
                  first := none
                  second := none }
                [] [] [] digits.reverse output))
            1 :=
        evalsToInTime_one
          (machine incomingCarry).step
          (step_columnSecond_finish_noCarry
            incomingCarry digits.reverse output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          (machine incomingCarry).step 1 1
          (cfg incomingCarry .columnFirst
            (columnState false)
            [] [] [] digits.reverse output)
          (cfg incomingCarry .columnSecond
            { borrow := false
              first := none
              second := none }
            [] [] [] digits.reverse output)
          (some
            (cfg incomingCarry .trim
              { borrow := false
                first := none
                second := none }
              [] [] [] digits.reverse output))
          firstStep routeStep
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine incomingCarry).step
          2 (digits.reverse.length + 1)
          (cfg incomingCarry .columnFirst
            (columnState false)
            [] [] [] digits.reverse output)
          (cfg incomingCarry .trim
            { borrow := false
              first := none
              second := none }
            [] [] [] digits.reverse output)
          (some
            (Turing.haltList
              (machine incomingCarry)
              (canonicalLittleEndian
                  digits.reverse.reverse ++
                output)))
          (by simpa using firstTwo)
          (trim_evalsInTime incomingCarry
            { borrow := false
              first := none
              second := none }
            digits.reverse output)
      convert complete using 1 <;>
        simp [finishWord, finishTime]
  | true =>
      have firstStep :
          StateTransition.EvalsToInTime
            (machine incomingCarry).step
            (cfg incomingCarry .columnFirst
              (columnState true)
              [] [] [] digits.reverse output)
            (some
              (cfg incomingCarry .columnSecond
                { borrow := true
                  first := none
                  second := none }
                [] [] [] digits.reverse output))
            1 :=
        evalsToInTime_one
          (machine incomingCarry).step
          (step_columnFirst_nil incomingCarry
            true [] [] digits.reverse output)
      have routeStep :
          StateTransition.EvalsToInTime
            (machine incomingCarry).step
            (cfg incomingCarry .columnSecond
              { borrow := true
                first := none
                second := none }
              [] [] [] digits.reverse output)
            (some
              (cfg incomingCarry .emit
                { borrow := true
                  first := none
                  second := none }
                [] [] [] (true :: digits.reverse)
                output))
            1 :=
        evalsToInTime_one
          (machine incomingCarry).step
          (step_columnSecond_finish_carry
            incomingCarry digits.reverse output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          (machine incomingCarry).step 1 1
          (cfg incomingCarry .columnFirst
            (columnState true)
            [] [] [] digits.reverse output)
          (cfg incomingCarry .columnSecond
            { borrow := true
              first := none
              second := none }
            [] [] [] digits.reverse output)
          (some
            (cfg incomingCarry .emit
              { borrow := true
                first := none
                second := none }
              [] [] [] (true :: digits.reverse)
              output))
          firstStep routeStep
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine incomingCarry).step
          2 ((true :: digits.reverse).length + 1)
          (cfg incomingCarry .columnFirst
            (columnState true)
            [] [] [] digits.reverse output)
          (cfg incomingCarry .emit
            { borrow := true
              first := none
              second := none }
            [] [] [] (true :: digits.reverse)
            output)
          (some
            (Turing.haltList
              (machine incomingCarry)
              ((true :: digits.reverse).reverse ++
                output)))
          (by simpa using firstTwo)
          (emit_evalsInTime incomingCarry
            { borrow := true
              first := none
              second := none }
            (true :: digits.reverse) output)
      convert complete using 1 <;>
        simp [finishWord, finishTime,
          List.reverse_cons, List.append_assoc]

end Undec.Core.Holant.Complexity.TM2BinaryAddition
