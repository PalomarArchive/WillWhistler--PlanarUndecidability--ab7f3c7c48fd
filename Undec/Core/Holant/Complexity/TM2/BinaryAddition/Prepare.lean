module

public import Undec.Core.Holant.Complexity.TM2.BinaryAddition.Definition

/-!
# Binary-addition input preparation

This module proves the exact parsing and order-restoring runs which turn
Undec.Core.Holant's encoded pair of little-endian words into two aligned machine stacks.
The preparation cost is exactly `3m + 2`, where `m` is the first word's
length.  Carry scanning and output finalisation are independent modules.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryAddition

open Turing
open Undec.Core.Holant.Complexity.TM2Run
open Undec.Core.Holant.Complexity.TM2BinaryComparison

/-- Parse the self-delimited first word onto reversal storage. -/
def scanFirst_evalsInTime
    (incomingCarry : Bool)
    (state : State)
    (first remaining stored aligned sum output :
      List Bool) :
    StateTransition.EvalsToInTime
      (machine incomingCarry).step
      (cfg incomingCarry .firstToken state
        (productFirstFrame first ++ remaining)
        stored aligned sum output)
      (some
        (cfg incomingCarry .align
          (storeFirst state (some true))
          remaining
          (first.reverse ++ stored)
          aligned sum output))
      (2 * first.length + 1) := by
  induction first generalizing state stored with
  | nil =>
      simpa [productFirstFrame] using
        (evalsToInTime_one
          (machine incomingCarry).step
          (step_firstToken_delimiter incomingCarry
            state remaining stored aligned
            sum output))
  | cons bit first induction =>
      have tokenStep :
          StateTransition.EvalsToInTime
            (machine incomingCarry).step
            (cfg incomingCarry .firstToken state
              (productFirstFrame
                  (bit :: first) ++ remaining)
              stored aligned sum output)
            (some
              (cfg incomingCarry .firstPayload
                (storeFirst state (some false))
                (bit ::
                  (productFirstFrame first ++
                    remaining))
                stored aligned sum output))
            1 :=
        evalsToInTime_one
          (machine incomingCarry).step
          (by
            simpa [productFirstFrame,
                List.append_assoc] using
              (step_firstToken_payload
                incomingCarry state bit
                (productFirstFrame first ++ remaining)
                stored aligned sum output))
      have payloadStep :
          StateTransition.EvalsToInTime
            (machine incomingCarry).step
            (cfg incomingCarry .firstPayload
              (storeFirst state (some false))
              (bit ::
                (productFirstFrame first ++
                  remaining))
              stored aligned sum output)
            (some
              (cfg incomingCarry .firstToken
                (storeFirst
                  (storeFirst state (some false))
                  (some bit))
                (productFirstFrame first ++ remaining)
                (bit :: stored) aligned sum output))
            1 :=
        evalsToInTime_one
          (machine incomingCarry).step
          (step_firstPayload incomingCarry
            (storeFirst state (some false))
            bit
            (productFirstFrame first ++ remaining)
            stored aligned sum output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          (machine incomingCarry).step 1 1
          (cfg incomingCarry .firstToken state
            (productFirstFrame
                (bit :: first) ++ remaining)
            stored aligned sum output)
          (cfg incomingCarry .firstPayload
            (storeFirst state (some false))
            (bit ::
              (productFirstFrame first ++
                remaining))
            stored aligned sum output)
          (some
            (cfg incomingCarry .firstToken
              (storeFirst
                (storeFirst state (some false))
                (some bit))
              (productFirstFrame first ++ remaining)
              (bit :: stored) aligned sum output))
          tokenStep payloadStep
      have tailRun :=
        induction
          (storeFirst
            (storeFirst state (some false))
            (some bit))
          (bit :: stored)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine incomingCarry).step 2
          (2 * first.length + 1)
          (cfg incomingCarry .firstToken state
            (productFirstFrame
                (bit :: first) ++ remaining)
            stored aligned sum output)
          (cfg incomingCarry .firstToken
            (storeFirst
              (storeFirst state (some false))
              (some bit))
            (productFirstFrame first ++ remaining)
            (bit :: stored) aligned sum output)
          (some
            (cfg incomingCarry .align
              (storeFirst
                (storeFirst
                  (storeFirst state (some false))
                  (some bit))
                (some true))
              remaining
              (first.reverse ++ bit :: stored)
              aligned sum output))
          (by simpa using firstTwo)
          tailRun
      convert complete using 1 <;>
        (simp [storeFirst, List.reverse_cons,
          List.append_assoc] <;> omega)

/-- Restore the parsed first word's little-endian order. -/
def align_evalsInTime
    (incomingCarry : Bool)
    (state : State)
    (input stored aligned sum output :
      List Bool) :
    StateTransition.EvalsToInTime
      (machine incomingCarry).step
      (cfg incomingCarry .align state
        input stored aligned sum output)
      (some
        (cfg incomingCarry .columnFirst
          (storeFirst state none)
          input [] (stored.reverse ++ aligned)
          sum output))
      (stored.length + 1) := by
  induction stored generalizing state aligned with
  | nil =>
      simpa using
        (evalsToInTime_one
          (machine incomingCarry).step
          (step_align_nil incomingCarry
            state input aligned sum output))
  | cons bit stored induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            (machine incomingCarry).step
            (cfg incomingCarry .align state
              input (bit :: stored) aligned
              sum output)
            (some
              (cfg incomingCarry .align
                (storeFirst state (some bit))
                input stored (bit :: aligned)
                sum output))
            1 :=
        evalsToInTime_one
          (machine incomingCarry).step
          (step_align_cons incomingCarry
            state bit stored input aligned
            sum output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine incomingCarry).step
          1 (stored.length + 1)
          (cfg incomingCarry .align state
            input (bit :: stored) aligned
            sum output)
          (cfg incomingCarry .align
            (storeFirst state (some bit))
            input stored (bit :: aligned)
            sum output)
          (some
            (cfg incomingCarry .columnFirst
              (storeFirst
                (storeFirst state (some bit)) none)
              input []
              (stored.reverse ++ bit :: aligned)
              sum output))
          firstStep
          (induction
            (storeFirst state (some bit))
            (bit :: aligned))
      convert complete using 1 <;>
        simp [storeFirst, List.reverse_cons,
          List.append_assoc]

/-- Parse and align the complete product prefix in exactly `3m+2` steps. -/
def prepare_evalsInTime
    (incomingCarry : Bool)
    (first second sum output : List Bool) :
    StateTransition.EvalsToInTime
      (machine incomingCarry).step
      (cfg incomingCarry .firstToken
        (columnState incomingCarry)
        (productFirstFrame first ++ second)
        [] [] sum output)
      (some
        (cfg incomingCarry .columnFirst
          (columnState incomingCarry)
          second [] first sum output))
      (3 * first.length + 2) := by
  have scan :=
    scanFirst_evalsInTime incomingCarry
      (columnState incomingCarry)
      first second [] [] sum output
  have align :=
    align_evalsInTime incomingCarry
      (storeFirst
        (columnState incomingCarry) (some true))
      second first.reverse [] sum output
  have complete :=
    StateTransition.EvalsToInTime.trans
      (machine incomingCarry).step
      (2 * first.length + 1)
      (first.reverse.length + 1)
      (cfg incomingCarry .firstToken
        (columnState incomingCarry)
        (productFirstFrame first ++ second)
        [] [] sum output)
      (cfg incomingCarry .align
        (storeFirst
          (columnState incomingCarry) (some true))
        second first.reverse [] sum output)
      (some
        (cfg incomingCarry .columnFirst
          (storeFirst
            (storeFirst
              (columnState incomingCarry) (some true))
            none)
          second []
          (first.reverse.reverse ++ [])
          sum output))
      (by simpa using scan)
      align
  convert complete using 1 <;>
    (simp [storeFirst, columnState] <;> omega)

end Undec.Core.Holant.Complexity.TM2BinaryAddition
