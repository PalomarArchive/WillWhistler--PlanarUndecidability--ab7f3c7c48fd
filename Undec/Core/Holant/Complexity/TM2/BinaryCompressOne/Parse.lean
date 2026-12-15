module

public import Undec.Core.Holant.Complexity.TM2.BinaryCompressOne.Local

/-!
# Binary one-index compression: exact product parsing

The first raw word is self-delimited by the public product encoding.  It is
parsed onto reversal storage and restored in little-endian order before the
comparison scan begins.  The exact `3m+2` cost depends only on the physical
length of that first word.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryCompressOne

open Turing
open Undec.Core.Holant.Complexity.TM2Run
open Undec.Core.Holant.Complexity.TM2BinaryComparison

/-- Parse the self-delimited removed-position word onto reversal storage. -/
def scanFirst_evalsInTime
    (state : State)
    (first remaining stored aligned decrement preserved output :
      List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .firstToken state
        (productFirstFrame first ++ remaining)
        stored aligned decrement preserved output)
      (some
        (cfg .align
          (storeFirst state (some true))
          remaining
          (first.reverse ++ stored)
          aligned decrement preserved output))
      (2 * first.length + 1) := by
  induction first generalizing state stored with
  | nil =>
      simpa [productFirstFrame] using
        (evalsToInTime_one machine.step
          (step_firstToken_delimiter state remaining
            stored aligned decrement preserved output))
  | cons bit first induction =>
      have tokenStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .firstToken state
              (productFirstFrame (bit :: first) ++ remaining)
              stored aligned decrement preserved output)
            (some
              (cfg .firstPayload
                (storeFirst state (some false))
                (bit :: productFirstFrame first ++ remaining)
                stored aligned decrement preserved output))
            1 :=
        evalsToInTime_one machine.step
          (by
            simpa [productFirstFrame,
                List.append_assoc] using
              (step_firstToken_payload state bit
                (productFirstFrame first ++ remaining)
                stored aligned decrement preserved output))
      have payloadStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .firstPayload
              (storeFirst state (some false))
              (bit :: productFirstFrame first ++ remaining)
              stored aligned decrement preserved output)
            (some
              (cfg .firstToken
                (storeFirst
                  (storeFirst state (some false))
                  (some bit))
                (productFirstFrame first ++ remaining)
                (bit :: stored) aligned decrement preserved output))
            1 :=
        evalsToInTime_one machine.step
          (step_firstPayload
            (storeFirst state (some false))
            bit (productFirstFrame first ++ remaining)
            stored aligned decrement preserved output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg .firstToken state
            (productFirstFrame (bit :: first) ++ remaining)
            stored aligned decrement preserved output)
          (cfg .firstPayload
            (storeFirst state (some false))
            (bit :: productFirstFrame first ++ remaining)
            stored aligned decrement preserved output)
          (some
            (cfg .firstToken
              (storeFirst
                (storeFirst state (some false))
                (some bit))
              (productFirstFrame first ++ remaining)
              (bit :: stored) aligned decrement preserved output))
          tokenStep payloadStep
      have tailRun :=
        induction
          (storeFirst
            (storeFirst state (some false))
            (some bit))
          (bit :: stored)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 2 (2 * first.length + 1)
          (cfg .firstToken state
            (productFirstFrame (bit :: first) ++ remaining)
            stored aligned decrement preserved output)
          (cfg .firstToken
            (storeFirst
              (storeFirst state (some false))
              (some bit))
            (productFirstFrame first ++ remaining)
            (bit :: stored) aligned decrement preserved output)
          (some
            (cfg .align
              (storeFirst
                (storeFirst
                  (storeFirst state (some false))
                  (some bit))
                (some true))
              remaining
              (first.reverse ++ bit :: stored)
              aligned decrement preserved output))
          (by simpa using firstTwo)
          tailRun
      convert complete using 1
      all_goals
        simp [storeFirst, List.reverse_cons,
          List.append_assoc]
      all_goals omega

/-- Restore the parsed first word's little-endian order. -/
def align_evalsInTime
    (state : State)
    (input stored aligned decrement preserved output :
      List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .align state input stored aligned decrement preserved output)
      (some
        (cfg .columnFirst
          (storeFirst state none)
          input [] (stored.reverse ++ aligned)
          decrement preserved output))
      (stored.length + 1) := by
  induction stored generalizing state aligned with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_align_nil state input aligned
            decrement preserved output))
  | cons bit stored induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .align state input (bit :: stored) aligned
              decrement preserved output)
            (some
              (cfg .align
                (storeFirst state (some bit))
                input stored (bit :: aligned)
                decrement preserved output))
            1 :=
        evalsToInTime_one machine.step
          (step_align_cons state bit stored input aligned
            decrement preserved output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          (cfg .align state input (bit :: stored) aligned
            decrement preserved output)
          (cfg .align
            (storeFirst state (some bit))
            input stored (bit :: aligned)
            decrement preserved output)
          (some
            (cfg .columnFirst
              (storeFirst
                (storeFirst state (some bit)) none)
              input []
              (stored.reverse ++ bit :: aligned)
              decrement preserved output))
          firstStep
          (induction
            (storeFirst state (some bit))
            (bit :: aligned))
      convert complete using 1 <;>
        simp [storeFirst, List.reverse_cons,
          List.append_assoc]

/-- Parse and align a complete encoded product prefix in exactly `3m+2`
steps. -/
def prepare_evalsInTime
    (first second decrement preserved output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .firstToken (columnState false)
        (productFirstFrame first ++ second)
        [] [] decrement preserved output)
      (some
        (cfg .columnFirst (columnState false)
          second [] first decrement preserved output))
      (3 * first.length + 2) := by
  have scan :=
    scanFirst_evalsInTime
      (columnState false)
      first second [] [] decrement preserved output
  have align :=
    align_evalsInTime
      (storeFirst (columnState false) (some true))
      second first.reverse [] decrement preserved output
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (2 * first.length + 1)
      (first.reverse.length + 1)
      (cfg .firstToken (columnState false)
        (productFirstFrame first ++ second)
        [] [] decrement preserved output)
      (cfg .align
        (storeFirst (columnState false) (some true))
        second first.reverse [] decrement preserved output)
      (some
        (cfg .columnFirst
          (storeFirst
            (storeFirst (columnState false) (some true))
            none)
          second [] (first.reverse.reverse ++ [])
          decrement preserved output))
      (by simpa using scan)
      align
  convert complete using 1
  all_goals simp [storeFirst, columnState]
  all_goals omega

end Undec.Core.Holant.Complexity.TM2BinaryCompressOne
