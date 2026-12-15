module

public import Undec.Core.Holant.Complexity.TM2.BinaryAddition.Prepare

/-!
# Exact binary-addition carry scan

This module proves the recursive run which consumes two aligned
little-endian words, carries across zero-padded columns, and accumulates the
raw sum digits in most-significant-first stack order.  It stops before the
terminal carry is routed, keeping finalisation independent.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryAddition

open Turing
open Undec.Core.Holant.Complexity.TM2Run
open Undec.Core.Holant.Complexity.TM2BinaryComparison

/-- Exact column-building cost, excluding terminal routing. -/
def buildTime : List Bool → List Bool → ℕ
  | [], [] => 0
  | _ :: firsts, [] =>
      2 + buildTime firsts []
  | [], _ :: seconds =>
      2 + buildTime [] seconds
  | _ :: firsts, _ :: seconds =>
      2 + buildTime firsts seconds

/-- Scan all occupied padded columns and accumulate the reversed raw sum
word. -/
def build_evalsInTime
    (incomingCarry carry : Bool)
    (first second sum output : List Bool) :
    StateTransition.EvalsToInTime
      (machine incomingCarry).step
      (cfg incomingCarry .columnFirst
        (columnState carry)
        second [] first sum output)
      (some
        (cfg incomingCarry .columnFirst
          (columnState
            (binaryCarryOut carry first second))
          [] [] []
          ((binarySumBits carry first second).reverse ++
            sum)
          output))
      (buildTime first second) :=
  match first, second with
  | [], [] => by
      simpa [buildTime, binaryCarryOut,
        binarySumBits_nil_nil] using
        StateTransition.EvalsToInTime.refl
          (machine incomingCarry).step
          (cfg incomingCarry .columnFirst
            (columnState carry)
            [] [] [] sum output)
  | first :: firsts, [] => by
      have firstStep :
          StateTransition.EvalsToInTime
            (machine incomingCarry).step
            (cfg incomingCarry .columnFirst
              (columnState carry)
              [] [] (first :: firsts)
              sum output)
            (some
              (cfg incomingCarry .columnSecond
                { borrow := carry
                  first := some first
                  second := none }
                [] [] firsts sum output))
            1 :=
        evalsToInTime_one
          (machine incomingCarry).step
          (step_columnFirst_cons incomingCarry
            carry first firsts [] [] sum output)
      have secondStep :
          StateTransition.EvalsToInTime
            (machine incomingCarry).step
            (cfg incomingCarry .columnSecond
              { borrow := carry
                first := some first
                second := none }
              [] [] firsts sum output)
            (some
              (cfg incomingCarry .columnFirst
                (columnState
                  (binaryCarryStep carry first false))
                [] [] firsts
                (binarySumBit carry first false :: sum)
                output))
            1 :=
        evalsToInTime_one
          (machine incomingCarry).step
          (step_columnSecond_firstOnly
            incomingCarry carry first firsts []
            sum output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          (machine incomingCarry).step 1 1
          (cfg incomingCarry .columnFirst
            (columnState carry)
            [] [] (first :: firsts)
            sum output)
          (cfg incomingCarry .columnSecond
            { borrow := carry
              first := some first
              second := none }
            [] [] firsts sum output)
          (some
            (cfg incomingCarry .columnFirst
              (columnState
                (binaryCarryStep carry first false))
              [] [] firsts
              (binarySumBit carry first false :: sum)
              output))
          firstStep secondStep
      have tailRun :=
        build_evalsInTime incomingCarry
          (binaryCarryStep carry first false)
          firsts []
          (binarySumBit carry first false :: sum)
          output
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine incomingCarry).step
          2 (buildTime firsts [])
          (cfg incomingCarry .columnFirst
            (columnState carry)
            [] [] (first :: firsts)
            sum output)
          (cfg incomingCarry .columnFirst
            (columnState
              (binaryCarryStep carry first false))
            [] [] firsts
            (binarySumBit carry first false :: sum)
            output)
          (some
            (cfg incomingCarry .columnFirst
              (columnState
                (binaryCarryOut
                  (binaryCarryStep carry first false)
                  firsts []))
              [] [] []
              ((binarySumBits
                    (binaryCarryStep carry first false)
                    firsts []).reverse ++
                binarySumBit carry first false :: sum)
              output))
          (by simpa using firstTwo)
          tailRun
      simpa [buildTime, binaryCarryOut,
        binarySumBits_cons_nil,
        List.reverse_cons, List.append_assoc,
        Nat.add_comm] using complete
  | [], second :: seconds => by
      have firstStep :
          StateTransition.EvalsToInTime
            (machine incomingCarry).step
            (cfg incomingCarry .columnFirst
              (columnState carry)
              (second :: seconds) [] []
              sum output)
            (some
              (cfg incomingCarry .columnSecond
                { borrow := carry
                  first := none
                  second := none }
                (second :: seconds) [] []
                sum output))
            1 :=
        evalsToInTime_one
          (machine incomingCarry).step
          (step_columnFirst_nil incomingCarry
            carry (second :: seconds) [] sum output)
      have secondStep :
          StateTransition.EvalsToInTime
            (machine incomingCarry).step
            (cfg incomingCarry .columnSecond
              { borrow := carry
                first := none
                second := none }
              (second :: seconds) [] []
              sum output)
            (some
              (cfg incomingCarry .columnFirst
                (columnState
                  (binaryCarryStep carry false second))
                seconds [] []
                (binarySumBit carry false second :: sum)
                output))
            1 :=
        evalsToInTime_one
          (machine incomingCarry).step
          (step_columnSecond_secondOnly
            incomingCarry carry second seconds []
            sum output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          (machine incomingCarry).step 1 1
          (cfg incomingCarry .columnFirst
            (columnState carry)
            (second :: seconds) [] []
            sum output)
          (cfg incomingCarry .columnSecond
            { borrow := carry
              first := none
              second := none }
            (second :: seconds) [] []
            sum output)
          (some
            (cfg incomingCarry .columnFirst
              (columnState
                (binaryCarryStep carry false second))
              seconds [] []
              (binarySumBit carry false second :: sum)
              output))
          firstStep secondStep
      have tailRun :=
        build_evalsInTime incomingCarry
          (binaryCarryStep carry false second)
          [] seconds
          (binarySumBit carry false second :: sum)
          output
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine incomingCarry).step
          2 (buildTime [] seconds)
          (cfg incomingCarry .columnFirst
            (columnState carry)
            (second :: seconds) [] []
            sum output)
          (cfg incomingCarry .columnFirst
            (columnState
              (binaryCarryStep carry false second))
            seconds [] []
            (binarySumBit carry false second :: sum)
            output)
          (some
            (cfg incomingCarry .columnFirst
              (columnState
                (binaryCarryOut
                  (binaryCarryStep carry false second)
                  [] seconds))
              [] [] []
              ((binarySumBits
                    (binaryCarryStep carry false second)
                    [] seconds).reverse ++
                binarySumBit carry false second :: sum)
              output))
          (by simpa using firstTwo)
          tailRun
      simpa [buildTime, binaryCarryOut,
        binarySumBits_nil_cons,
        List.reverse_cons, List.append_assoc,
        Nat.add_comm] using complete
  | first :: firsts, second :: seconds => by
      have firstStep :
          StateTransition.EvalsToInTime
            (machine incomingCarry).step
            (cfg incomingCarry .columnFirst
              (columnState carry)
              (second :: seconds) []
              (first :: firsts) sum output)
            (some
              (cfg incomingCarry .columnSecond
                { borrow := carry
                  first := some first
                  second := none }
                (second :: seconds) []
                firsts sum output))
            1 :=
        evalsToInTime_one
          (machine incomingCarry).step
          (step_columnFirst_cons incomingCarry
            carry first firsts
            (second :: seconds) [] sum output)
      have secondStep :
          StateTransition.EvalsToInTime
            (machine incomingCarry).step
            (cfg incomingCarry .columnSecond
              { borrow := carry
                first := some first
                second := none }
              (second :: seconds) []
              firsts sum output)
            (some
              (cfg incomingCarry .columnFirst
                (columnState
                  (binaryCarryStep carry first second))
                seconds [] firsts
                (binarySumBit carry first second :: sum)
                output))
            1 :=
        evalsToInTime_one
          (machine incomingCarry).step
          (step_columnSecond_both incomingCarry
            carry first second firsts seconds []
            sum output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          (machine incomingCarry).step 1 1
          (cfg incomingCarry .columnFirst
            (columnState carry)
            (second :: seconds) []
            (first :: firsts) sum output)
          (cfg incomingCarry .columnSecond
            { borrow := carry
              first := some first
              second := none }
            (second :: seconds) []
            firsts sum output)
          (some
            (cfg incomingCarry .columnFirst
              (columnState
                (binaryCarryStep carry first second))
              seconds [] firsts
              (binarySumBit carry first second :: sum)
              output))
          firstStep secondStep
      have tailRun :=
        build_evalsInTime incomingCarry
          (binaryCarryStep carry first second)
          firsts seconds
          (binarySumBit carry first second :: sum)
          output
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine incomingCarry).step
          2 (buildTime firsts seconds)
          (cfg incomingCarry .columnFirst
            (columnState carry)
            (second :: seconds) []
            (first :: firsts) sum output)
          (cfg incomingCarry .columnFirst
            (columnState
              (binaryCarryStep carry first second))
            seconds [] firsts
            (binarySumBit carry first second :: sum)
            output)
          (some
            (cfg incomingCarry .columnFirst
              (columnState
                (binaryCarryOut
                  (binaryCarryStep carry first second)
                  firsts seconds))
              [] [] []
              ((binarySumBits
                    (binaryCarryStep carry first second)
                    firsts seconds).reverse ++
                binarySumBit carry first second :: sum)
              output))
          (by simpa using firstTwo)
          tailRun
      simpa [buildTime, binaryCarryOut,
        binarySumBits_cons_cons,
        List.reverse_cons, List.append_assoc,
        Nat.add_comm] using complete
termination_by
  first.length + second.length

end Undec.Core.Holant.Complexity.TM2BinaryAddition
