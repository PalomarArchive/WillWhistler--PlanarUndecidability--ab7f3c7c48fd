module

public import Undec.Core.Holant.Complexity.TM2.BinaryCompressOne.Parse

/-!
# Binary one-index compression: retaining comparison

The padded borrow scan decides `removed < index`.  In the same physical pass
it retains every actual bit of the index, in reverse order, and leaves the
private decrement stack untouched.  There are exactly two transitions per
occupied padded column.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryCompressOne

open Turing
open Undec.Core.Holant.Complexity.TM2Run
open Undec.Core.Holant.Complexity.TM2BinaryComparison

/-- The retaining comparison has the shared two-steps-per-column cost. -/
abbrev buildTime : List Bool → List Bool → ℕ :=
  TM2BinarySubtraction.buildTime

/-- Scan every padded column and retain an order-restorable copy of the
index word. -/
def build_evalsInTime
    (borrow : Bool)
    (first second decrement preserved output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .columnFirst (columnState borrow)
        second [] first decrement preserved output)
      (some
        (cfg .columnFirst
          (columnState
            (binaryBorrowOut borrow first second))
          [] [] [] decrement
          (second.reverse ++ preserved)
          output))
      (buildTime first second) :=
  match first, second with
  | [], [] => by
      simpa [buildTime, TM2BinarySubtraction.buildTime,
        binaryBorrowOut] using
        StateTransition.EvalsToInTime.refl machine.step
          (cfg .columnFirst (columnState borrow)
            [] [] [] decrement preserved output)
  | first :: firsts, [] => by
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .columnFirst (columnState borrow)
              [] [] (first :: firsts) decrement preserved output)
            (some
              (cfg .columnSecond
                { borrow := borrow
                  first := some first
                  second := none }
                [] [] firsts decrement preserved output))
            1 :=
        evalsToInTime_one machine.step
          (step_columnFirst_cons borrow first
            firsts [] [] decrement preserved output)
      have secondStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .columnSecond
              { borrow := borrow
                first := some first
                second := none }
              [] [] firsts decrement preserved output)
            (some
              (cfg .columnFirst
                (columnState
                  (binaryBorrowStep borrow first false))
                [] [] firsts decrement preserved output))
            1 :=
        evalsToInTime_one machine.step
          (step_columnSecond_firstOnly borrow first firsts []
            decrement preserved output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg .columnFirst (columnState borrow)
            [] [] (first :: firsts) decrement preserved output)
          (cfg .columnSecond
            { borrow := borrow
              first := some first
              second := none }
            [] [] firsts decrement preserved output)
          (some
            (cfg .columnFirst
              (columnState
                (binaryBorrowStep borrow first false))
              [] [] firsts decrement preserved output))
          firstStep secondStep
      have tailRun :=
        build_evalsInTime
          (binaryBorrowStep borrow first false)
          firsts [] decrement preserved output
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 2 (buildTime firsts [])
          (cfg .columnFirst (columnState borrow)
            [] [] (first :: firsts) decrement preserved output)
          (cfg .columnFirst
            (columnState
              (binaryBorrowStep borrow first false))
            [] [] firsts decrement preserved output)
          (some
            (cfg .columnFirst
              (columnState
                (binaryBorrowOut
                  (binaryBorrowStep borrow first false)
                  firsts []))
              [] [] [] decrement preserved output))
          (by simpa using firstTwo)
          tailRun
      simpa [buildTime, TM2BinarySubtraction.buildTime,
        binaryBorrowOut, Nat.add_comm] using complete
  | [], second :: seconds => by
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .columnFirst (columnState borrow)
              (second :: seconds) [] []
              decrement preserved output)
            (some
              (cfg .columnSecond
                { borrow := borrow
                  first := none
                  second := none }
                (second :: seconds) [] []
                decrement preserved output))
            1 :=
        evalsToInTime_one machine.step
          (step_columnFirst_nil borrow
            (second :: seconds) [] decrement preserved output)
      have secondStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .columnSecond
              { borrow := borrow
                first := none
                second := none }
              (second :: seconds) [] []
              decrement preserved output)
            (some
              (cfg .columnFirst
                (columnState
                  (binaryBorrowStep borrow false second))
                seconds [] [] decrement
                (second :: preserved) output))
            1 :=
        evalsToInTime_one machine.step
          (step_columnSecond_secondOnly borrow second seconds []
            decrement preserved output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg .columnFirst (columnState borrow)
            (second :: seconds) [] []
            decrement preserved output)
          (cfg .columnSecond
            { borrow := borrow
              first := none
              second := none }
            (second :: seconds) [] []
            decrement preserved output)
          (some
            (cfg .columnFirst
              (columnState
                (binaryBorrowStep borrow false second))
              seconds [] [] decrement
              (second :: preserved) output))
          firstStep secondStep
      have tailRun :=
        build_evalsInTime
          (binaryBorrowStep borrow false second)
          [] seconds decrement (second :: preserved) output
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 2 (buildTime [] seconds)
          (cfg .columnFirst (columnState borrow)
            (second :: seconds) [] []
            decrement preserved output)
          (cfg .columnFirst
            (columnState
              (binaryBorrowStep borrow false second))
            seconds [] [] decrement
            (second :: preserved) output)
          (some
            (cfg .columnFirst
              (columnState
                (binaryBorrowOut
                  (binaryBorrowStep borrow false second)
                  [] seconds))
              [] [] [] decrement
              (seconds.reverse ++ second :: preserved)
              output))
          (by simpa using firstTwo)
          tailRun
      simpa [buildTime, TM2BinarySubtraction.buildTime,
        binaryBorrowOut, List.reverse_cons,
        List.append_assoc, Nat.add_comm] using complete
  | first :: firsts, second :: seconds => by
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .columnFirst (columnState borrow)
              (second :: seconds) []
              (first :: firsts) decrement preserved output)
            (some
              (cfg .columnSecond
                { borrow := borrow
                  first := some first
                  second := none }
                (second :: seconds) []
                firsts decrement preserved output))
            1 :=
        evalsToInTime_one machine.step
          (step_columnFirst_cons borrow first firsts
            (second :: seconds) []
            decrement preserved output)
      have secondStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .columnSecond
              { borrow := borrow
                first := some first
                second := none }
              (second :: seconds) []
              firsts decrement preserved output)
            (some
              (cfg .columnFirst
                (columnState
                  (binaryBorrowStep borrow first second))
                seconds [] firsts decrement
                (second :: preserved) output))
            1 :=
        evalsToInTime_one machine.step
          (step_columnSecond_both borrow first second
            firsts seconds [] decrement preserved output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg .columnFirst (columnState borrow)
            (second :: seconds) []
            (first :: firsts) decrement preserved output)
          (cfg .columnSecond
            { borrow := borrow
              first := some first
              second := none }
            (second :: seconds) []
            firsts decrement preserved output)
          (some
            (cfg .columnFirst
              (columnState
                (binaryBorrowStep borrow first second))
              seconds [] firsts decrement
              (second :: preserved) output))
          firstStep secondStep
      have tailRun :=
        build_evalsInTime
          (binaryBorrowStep borrow first second)
          firsts seconds decrement
          (second :: preserved) output
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 2 (buildTime firsts seconds)
          (cfg .columnFirst (columnState borrow)
            (second :: seconds) []
            (first :: firsts) decrement preserved output)
          (cfg .columnFirst
            (columnState
              (binaryBorrowStep borrow first second))
            seconds [] firsts decrement
            (second :: preserved) output)
          (some
            (cfg .columnFirst
              (columnState
                (binaryBorrowOut
                  (binaryBorrowStep borrow first second)
                  firsts seconds))
              [] [] [] decrement
              (seconds.reverse ++ second :: preserved)
              output))
          (by simpa using firstTwo)
          tailRun
      simpa [buildTime, TM2BinarySubtraction.buildTime,
        binaryBorrowOut, List.reverse_cons,
        List.append_assoc, Nat.add_comm] using complete
termination_by
  first.length + second.length

end Undec.Core.Holant.Complexity.TM2BinaryCompressOne
