module

public import Undec.Core.Holant.Complexity.TM2.BinaryCompressOne.Decrement

/-!
# Binary one-index compression: canonical cleanup

Both comparison outcomes end in a literal standard halt.  A failed
predecessor borrow discards its wrapped digits; every successful word passes
through the same high-zero trim and order-restoring emission.  The combined
terminal theorem exposes the exact branch-dependent time.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryCompressOne

open Turing
open Undec.Core.Holant.Complexity.TM2Run
open Undec.Core.Holant.Complexity.TM2BinaryComparison

/-- Discard a wrapped predecessor word after underflow. -/
def discardPreserved_evalsInTime
    (state : State)
    (stored output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .discardPreserved state
        [] [] [] [] stored output)
      (some (Turing.haltList machine output))
      (stored.length + 1) := by
  induction stored generalizing state with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_discardPreserved_nil state output))
  | cons bit stored induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .discardPreserved state
              [] [] [] [] (bit :: stored) output)
            (some
              (cfg .discardPreserved
                (storeFirst state (some bit))
                [] [] [] [] stored output))
            1 :=
        evalsToInTime_one machine.step
          (step_discardPreserved_cons state bit stored output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          (cfg .discardPreserved state
            [] [] [] [] (bit :: stored) output)
          (cfg .discardPreserved
            (storeFirst state (some bit))
            [] [] [] [] stored output)
          (some (Turing.haltList machine output))
          firstStep
          (induction (storeFirst state (some bit)))
      simpa [Nat.add_comm] using complete

/-- Emit a most-significant-first stored word while restoring
little-endian order. -/
def emitPreserved_evalsInTime
    (state : State)
    (stored output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .emitPreserved state
        [] [] [] [] stored output)
      (some
        (Turing.haltList machine
          (stored.reverse ++ output)))
      (stored.length + 1) := by
  induction stored generalizing state output with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_emitPreserved_nil state output))
  | cons bit stored induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .emitPreserved state
              [] [] [] [] (bit :: stored) output)
            (some
              (cfg .emitPreserved
                (storeFirst state (some bit))
                [] [] [] [] stored (bit :: output)))
            1 :=
        evalsToInTime_one machine.step
          (step_emitPreserved_cons state bit stored output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          (cfg .emitPreserved state
            [] [] [] [] (bit :: stored) output)
          (cfg .emitPreserved
            (storeFirst state (some bit))
            [] [] [] [] stored (bit :: output))
          (some
            (Turing.haltList machine
              (stored.reverse ++ bit :: output)))
          firstStep
          (induction
            (storeFirst state (some bit))
            (bit :: output))
      convert complete using 1 <;>
        simp [List.reverse_cons,
          List.append_assoc, Nat.add_comm]

/-- Skip inactive high bits, then emit the remaining canonical word. -/
def trimPreserved_evalsInTime
    (state : State)
    (stored output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .trimPreserved state
        [] [] [] [] stored output)
      (some
        (Turing.haltList machine
          (canonicalLittleEndian stored.reverse ++ output)))
      (stored.length + 1) := by
  induction stored generalizing state with
  | nil =>
      simpa [canonicalLittleEndian] using
        (evalsToInTime_one machine.step
          (step_trimPreserved_nil state output))
  | cons bit stored induction =>
      cases bit with
      | false =>
          have firstStep :
              StateTransition.EvalsToInTime
                machine.step
                (cfg .trimPreserved state
                  [] [] [] [] (false :: stored) output)
                (some
                  (cfg .trimPreserved
                    (storeFirst state (some false))
                    [] [] [] [] stored output))
                1 :=
            evalsToInTime_one machine.step
              (step_trimPreserved_false state stored output)
          have complete :=
            StateTransition.EvalsToInTime.trans
              machine.step 1 (stored.length + 1)
              (cfg .trimPreserved state
                [] [] [] [] (false :: stored) output)
              (cfg .trimPreserved
                (storeFirst state (some false))
                [] [] [] [] stored output)
              (some
                (Turing.haltList machine
                  (canonicalLittleEndian
                      stored.reverse ++
                    output)))
              firstStep
              (induction
                (storeFirst state (some false)))
          convert complete using 1 <;>
            simp [List.reverse_cons, Nat.add_comm]
      | true =>
          have firstStep :
              StateTransition.EvalsToInTime
                machine.step
                (cfg .trimPreserved state
                  [] [] [] [] (true :: stored) output)
                (some
                  (cfg .emitPreserved
                    (storeFirst state (some true))
                    [] [] [] [] stored (true :: output)))
                1 :=
            evalsToInTime_one machine.step
              (step_trimPreserved_true state stored output)
          have complete :=
            StateTransition.EvalsToInTime.trans
              machine.step 1 (stored.length + 1)
              (cfg .trimPreserved state
                [] [] [] [] (true :: stored) output)
              (cfg .emitPreserved
                (storeFirst state (some true))
                [] [] [] [] stored (true :: output))
              (some
                (Turing.haltList machine
                  (stored.reverse ++ true :: output)))
              firstStep
              (emitPreserved_evalsInTime
                (storeFirst state (some true))
                stored (true :: output))
          convert complete using 1 <;>
            simp [List.reverse_cons,
              List.append_assoc, Nat.add_comm]

/-- Complete the cleanup route selected by a predecessor result. -/
def decrementRoute_evalsInTime
    (state : State)
    (route : Bool × List Bool)
    (output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (decrementRouteLabel route) state
        [] [] [] [] route.2 output)
      (some
        (Turing.haltList machine
          ((if route.1 then
              []
            else
              canonicalLittleEndian route.2.reverse) ++
            output)))
      (route.2.length + 1) := by
  rcases route with ⟨underflow, stored⟩
  cases underflow with
  | false =>
      simpa [decrementRouteLabel] using
        (trimPreserved_evalsInTime state stored output)
  | true =>
      simpa [decrementRouteLabel] using
        (discardPreserved_evalsInTime state stored output)

/-- Starting at the unit-decrement label, compute canonical truncated
predecessor in exactly two passes over the physical word. -/
def predecessor_evalsInTime
    (state : State)
    (bits output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .decrement state
        [] [] [] bits [] output)
      (some
        (Turing.haltList machine
          (binaryTruncatedDifferenceBits true bits [] ++ output)))
      (2 * bits.length + 2) := by
  let route := decrementRoute bits []
  have core :=
    decrement_evalsInTime state bits [] output
  have cleanup :=
    decrementRoute_evalsInTime
      (storeFirst state none) route output
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (bits.length + 1)
      (route.2.length + 1)
      (cfg .decrement state
        [] [] [] bits [] output)
      (cfg (decrementRouteLabel route)
        (storeFirst state none)
        [] [] [] [] route.2 output)
      (some
        (Turing.haltList machine
          ((if route.1 then
              []
            else
              canonicalLittleEndian route.2.reverse) ++
            output)))
      (by simpa [route] using core)
      cleanup
  have hroute :=
    decrementRoute_eq bits []
  have hlength :
      (decrementRoute bits []).2.length =
        bits.length := by
    simpa using decrementRoute_length bits []
  have hword :
      (if (decrementRoute bits []).1 then
          []
        else
          canonicalLittleEndian
            (decrementRoute bits []).2.reverse) =
        binaryTruncatedDifferenceBits true bits [] := by
    simp only [hroute, List.append_nil,
      List.reverse_reverse]
    cases hborrow :
        binaryBorrowOut true bits [] <;>
      simp [binaryTruncatedDifferenceBits, hborrow]
  have htime :
      (decrementRoute bits []).2.length + 1 +
          (bits.length + 1) =
        2 * bits.length + 2 := by
    omega
  simpa only [route, hword, htime] using complete

/-- Word emitted after the retaining comparison. -/
def finishWord
    (finalBorrow : Bool)
    (index : List Bool) : List Bool :=
  if finalBorrow then
    binaryTruncatedDifferenceBits true index []
  else
    canonicalLittleEndian index

/-- Exact branch-dependent terminal time. -/
def finishTime
    (finalBorrow : Bool)
    (index : List Bool) : ℕ :=
  if finalBorrow then
    3 * index.length + 5
  else
    index.length + 3

/-- Route an exhausted comparison through unchanged canonicalisation or
canonical predecessor and reach the literal standard halt. -/
def finish_evalsInTime
    (finalBorrow : Bool)
    (index output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .columnFirst (columnState finalBorrow)
        [] [] [] [] index.reverse output)
      (some
        (Turing.haltList machine
          (finishWord finalBorrow index ++ output)))
      (finishTime finalBorrow index) := by
  cases finalBorrow with
  | false =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .columnFirst (columnState false)
              [] [] [] [] index.reverse output)
            (some
              (cfg .columnSecond
                { borrow := false
                  first := none
                  second := none }
                [] [] [] [] index.reverse output))
            1 :=
        evalsToInTime_one machine.step
          (step_columnFirst_nil false [] [] []
            index.reverse output)
      have routeStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .columnSecond
              { borrow := false
                first := none
                second := none }
              [] [] [] [] index.reverse output)
            (some
              (cfg .trimPreserved
                { borrow := false
                  first := none
                  second := none }
                [] [] [] [] index.reverse output))
            1 :=
        evalsToInTime_one machine.step
          (step_columnSecond_finish_noBorrow
            [] index.reverse output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg .columnFirst (columnState false)
            [] [] [] [] index.reverse output)
          (cfg .columnSecond
            { borrow := false
              first := none
              second := none }
            [] [] [] [] index.reverse output)
          (some
            (cfg .trimPreserved
              { borrow := false
                first := none
                second := none }
              [] [] [] [] index.reverse output))
          firstStep routeStep
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 2 (index.reverse.length + 1)
          (cfg .columnFirst (columnState false)
            [] [] [] [] index.reverse output)
          (cfg .trimPreserved
            { borrow := false
              first := none
              second := none }
            [] [] [] [] index.reverse output)
          (some
            (Turing.haltList machine
              (canonicalLittleEndian
                  index.reverse.reverse ++ output)))
          (by simpa using firstTwo)
          (trimPreserved_evalsInTime
            { borrow := false
              first := none
              second := none }
            index.reverse output)
      convert complete using 1 <;>
        simp [finishWord, finishTime]
  | true =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .columnFirst (columnState true)
              [] [] [] [] index.reverse output)
            (some
              (cfg .columnSecond
                { borrow := true
                  first := none
                  second := none }
                [] [] [] [] index.reverse output))
            1 :=
        evalsToInTime_one machine.step
          (step_columnFirst_nil true [] [] []
            index.reverse output)
      have routeStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .columnSecond
              { borrow := true
                first := none
                second := none }
              [] [] [] [] index.reverse output)
            (some
              (cfg .reversePreserved
                { borrow := true
                  first := none
                  second := none }
                [] [] [] [] index.reverse output))
            1 :=
        evalsToInTime_one machine.step
          (step_columnSecond_finish_borrow
            [] index.reverse output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg .columnFirst (columnState true)
            [] [] [] [] index.reverse output)
          (cfg .columnSecond
            { borrow := true
              first := none
              second := none }
            [] [] [] [] index.reverse output)
          (some
            (cfg .reversePreserved
              { borrow := true
                first := none
                second := none }
              [] [] [] [] index.reverse output))
          firstStep routeStep
      have reversed :=
        reversePreserved_evalsInTime
          { borrow := true
            first := none
            second := none }
          index.reverse [] output
      have firstThree :=
        StateTransition.EvalsToInTime.trans
          machine.step 2 (index.reverse.length + 1)
          (cfg .columnFirst (columnState true)
            [] [] [] [] index.reverse output)
          (cfg .reversePreserved
            { borrow := true
              first := none
              second := none }
            [] [] [] [] index.reverse output)
          (some
            (cfg .decrement (columnState true)
              [] [] [] (index.reverse.reverse ++ []) [] output))
          (by simpa using firstTwo)
          reversed
      have predecessor :=
        predecessor_evalsInTime
          (columnState true) index output
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step
          (2 + (index.reverse.length + 1))
          (2 * index.length + 2)
          (cfg .columnFirst (columnState true)
            [] [] [] [] index.reverse output)
          (cfg .decrement (columnState true)
            [] [] [] index [] output)
          (some
            (Turing.haltList machine
              (binaryTruncatedDifferenceBits true index [] ++ output)))
          (by
            simpa [Nat.add_comm, Nat.add_left_comm,
              Nat.add_assoc] using firstThree)
          predecessor
      convert complete using 1
      all_goals simp [finishWord, finishTime]
      all_goals omega

end Undec.Core.Holant.Complexity.TM2BinaryCompressOne
