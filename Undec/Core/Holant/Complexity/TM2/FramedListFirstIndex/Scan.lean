module

public import Undec.Core.Holant.Complexity.TM2.FramedListFirstIndex.Increment

/-!
# Exact physical scan for framed-list first index

The outer recursion follows only physical list frames.  Each frame is
captured in reverse, compared literally with the once-parsed target, and
then takes one of two explicit routes:

* equality clears the comparison copy, discards the untouched public
  suffix, and halts with the current counter;
* inequality restores the target, increments the canonical counter once,
  and recurses on the remaining physical frames.

The final `11` list token clears the retained target and reaches the
literal standard halt.  No semantic element is used as a transition
counter.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2FramedListFirstIndex

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- Exact time to capture one payload and consume its `10` separator. -/
def frameScanTime (payload : List Bool) : ℕ :=
  2 * payload.length + 2

/-- Capture one raw framed payload in reverse and enter comparison. -/
def rawFrame_evalsInTime
    (state : State)
    (payload remaining target targetRestore elementReverse carry output :
      List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .listToken state
        (framedListPayload payload ++
          [true, false] ++ remaining)
        target targetRestore elementReverse carry output)
      (some
        (cfg .compareElement initialState remaining
          target targetRestore
          (payload.reverse ++ elementReverse)
          carry output))
      (frameScanTime payload) := by
  induction payload generalizing state elementReverse with
  | nil =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .listToken state
              (true :: false :: remaining)
              target targetRestore elementReverse carry output)
            (some
              (cfg .listControl
                (storeElement state (some true))
                (false :: remaining)
                target targetRestore elementReverse carry output))
            1 :=
        evalsToInTime_one machine.step
          (step_listToken_control state false remaining
            target targetRestore elementReverse carry output)
      have secondStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .listControl
              (storeElement state (some true))
              (false :: remaining)
              target targetRestore elementReverse carry output)
            (some
              (cfg .compareElement initialState remaining
                target targetRestore elementReverse carry output))
            1 :=
        evalsToInTime_one machine.step
          (step_list_separator
            (storeElement state (some true))
            remaining target targetRestore
            elementReverse carry output)
      simpa [frameScanTime] using
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg .listToken state
            (true :: false :: remaining)
            target targetRestore elementReverse carry output)
          (cfg .listControl
            (storeElement state (some true))
            (false :: remaining)
            target targetRestore elementReverse carry output)
          (some
            (cfg .compareElement initialState remaining
              target targetRestore elementReverse carry output))
          firstStep secondStep
  | cons bit payload induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .listToken state
              (framedListPayload (bit :: payload) ++
                [true, false] ++ remaining)
              target targetRestore elementReverse carry output)
            (some
              (cfg .listPayload
                (storeElement state (some false))
                (bit ::
                  (framedListPayload payload ++
                    [true, false] ++ remaining))
                target targetRestore elementReverse carry output))
            1 :=
        evalsToInTime_one machine.step
          (by
            simpa [List.append_assoc] using
              (step_listToken_payload state bit
                (framedListPayload payload ++
                  [true, false] ++ remaining)
                target targetRestore elementReverse carry output))
      have secondStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .listPayload
              (storeElement state (some false))
              (bit ::
                (framedListPayload payload ++
                  [true, false] ++ remaining))
              target targetRestore elementReverse carry output)
            (some
              (cfg .listToken
                (storeElement
                  (storeElement state (some false))
                  (some bit))
                (framedListPayload payload ++
                  [true, false] ++ remaining)
                target targetRestore (bit :: elementReverse)
                carry output))
            1 :=
        evalsToInTime_one machine.step
          (step_listPayload
            (storeElement state (some false))
            bit
            (framedListPayload payload ++
              [true, false] ++ remaining)
            target targetRestore elementReverse carry output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg .listToken state
            (framedListPayload (bit :: payload) ++
              [true, false] ++ remaining)
            target targetRestore elementReverse carry output)
          (cfg .listPayload
            (storeElement state (some false))
            (bit ::
              (framedListPayload payload ++
                [true, false] ++ remaining))
            target targetRestore elementReverse carry output)
          (some
            (cfg .listToken
              (storeElement
                (storeElement state (some false))
                (some bit))
              (framedListPayload payload ++
                [true, false] ++ remaining)
              target targetRestore (bit :: elementReverse)
              carry output))
          firstStep secondStep
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 2 (frameScanTime payload)
          (cfg .listToken state
            (framedListPayload (bit :: payload) ++
              [true, false] ++ remaining)
            target targetRestore elementReverse carry output)
          (cfg .listToken
            (storeElement
              (storeElement state (some false))
              (some bit))
            (framedListPayload payload ++
              [true, false] ++ remaining)
            target targetRestore (bit :: elementReverse)
            carry output)
          (some
            (cfg .compareElement initialState remaining
              target targetRestore
              (payload.reverse ++ bit :: elementReverse)
              carry output))
          (by simpa using firstTwo)
          (induction
            (storeElement
              (storeElement state (some false))
              (some bit))
            (bit :: elementReverse))
      convert complete using 1
      · simp [List.reverse_cons, List.append_assoc]
      · simp [frameScanTime]
        omega

/-- The physical `11` terminator clears the retained target and halts. -/
def finish_evalsInTime
    (state : State)
    (target output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .listToken state [true, true]
        target [] [] [] output)
      (some (Turing.haltList machine output))
      (target.length + 3) := by
  have firstStep :
      StateTransition.EvalsToInTime
        machine.step
        (cfg .listToken state [true, true]
          target [] [] [] output)
        (some
          (cfg .listControl
            (storeElement state (some true))
            [true] target [] [] [] output))
        1 :=
    evalsToInTime_one machine.step
      (step_listToken_control state true []
        target [] [] [] output)
  have secondStep :
      StateTransition.EvalsToInTime
        machine.step
        (cfg .listControl
          (storeElement state (some true))
          [true] target [] [] [] output)
        (some
          (cfg .cleanupTarget
            (storeElement
              (storeElement state (some true))
              (some true))
            [] target [] [] [] output))
        1 :=
    evalsToInTime_one machine.step
      (step_list_finish
        (storeElement state (some true))
        target [] [] [] output)
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step 1 1
      (cfg .listToken state [true, true]
        target [] [] [] output)
      (cfg .listControl
        (storeElement state (some true))
        [true] target [] [] [] output)
      (some
        (cfg .cleanupTarget
          (storeElement
            (storeElement state (some true))
            (some true))
          [] target [] [] [] output))
      firstStep secondStep
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step 2 (target.length + 1)
      (cfg .listToken state [true, true]
        target [] [] [] output)
      (cfg .cleanupTarget
        (storeElement
          (storeElement state (some true))
          (some true))
        [] target [] [] [] output)
      (some (Turing.haltList machine output))
      (by simpa using firstTwo)
      (cleanupTarget_evalsInTime
        (storeElement
          (storeElement state (some true))
          (some true))
        target output)
  simpa [Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

/-- Exact recursive scan cost from a canonical counter offset. -/
def firstIndexScanTime
    (target : List Bool) (offset : ℕ) :
    List (List Bool) → ℕ
  | [] => target.length + 3
  | value :: values =>
      frameScanTime value +
        if value = target then
          3 * value.length + 2 +
            (listBitEncoding bitstringEncoding).size values + 1
        else
          comparisonFailureTime
              value.reverse target.reverse 0 +
            incrementTime (natBitEncoding.encode offset) +
              firstIndexScanTime target (offset + 1) values

/-- Scan a canonical framed raw-word list from an arbitrary canonical
counter offset. -/
def list_evalsInTime
    (target : List Bool)
    (values : List (List Bool))
    (offset : ℕ)
    (state : State) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .listToken state
        ((listBitEncoding bitstringEncoding).encode values)
        target.reverse [] [] []
        (natBitEncoding.encode offset))
      (some
        (Turing.haltList machine
          (natBitEncoding.encode
            (offset + values.idxOf target))))
      (firstIndexScanTime target offset values) := by
  induction values generalizing offset state with
  | nil =>
      simpa [firstIndexScanTime,
        listBitEncoding_encode_nil] using
        (finish_evalsInTime state target.reverse
          (natBitEncoding.encode offset))
  | cons value values induction =>
      by_cases hequal : value = target
      · subst value
        have frameRun :=
          rawFrame_evalsInTime state target
            ((listBitEncoding bitstringEncoding).encode values)
            target.reverse [] [] []
            (natBitEncoding.encode offset)
        have compareRun :=
          equalWords_evalsInTime target.reverse
            ((listBitEncoding bitstringEncoding).encode values)
            [] (natBitEncoding.encode offset)
        have discardRun :=
          discardInput_evalsInTime initialState
            ((listBitEncoding bitstringEncoding).encode values)
            (natBitEncoding.encode offset)
        have firstTwo :=
          StateTransition.EvalsToInTime.trans
            machine.step
            (frameScanTime target)
            (3 * target.reverse.length + 2)
            (cfg .listToken state
              ((listBitEncoding bitstringEncoding).encode
                (target :: values))
              target.reverse [] [] []
              (natBitEncoding.encode offset))
            (cfg .compareElement initialState
              ((listBitEncoding bitstringEncoding).encode values)
              target.reverse [] target.reverse []
              (natBitEncoding.encode offset))
            (some
              (cfg .discardInput initialState
                ((listBitEncoding bitstringEncoding).encode values)
                [] [] [] []
                (natBitEncoding.encode offset)))
            (by
              simpa only [listBitEncoding_encode_cons,
                framedListElement,
                bitstringEncoding_encode,
                List.append_nil] using frameRun)
            compareRun
        have complete :=
          StateTransition.EvalsToInTime.trans
            machine.step
            (frameScanTime target +
              (3 * target.reverse.length + 2))
            ((listBitEncoding bitstringEncoding).size values + 1)
            (cfg .listToken state
              ((listBitEncoding bitstringEncoding).encode
                (target :: values))
              target.reverse [] [] []
              (natBitEncoding.encode offset))
            (cfg .discardInput initialState
              ((listBitEncoding bitstringEncoding).encode values)
              [] [] [] []
              (natBitEncoding.encode offset))
            (some
              (Turing.haltList machine
                (natBitEncoding.encode offset)))
            (by
              simpa [Nat.add_comm, Nat.add_left_comm,
                Nat.add_assoc] using firstTwo)
            (by
              simpa [BitEncoding.size] using discardRun)
        have hindex :
            (target :: values).idxOf target = 0 :=
          List.idxOf_cons_self
        simpa [firstIndexScanTime, hindex,
          List.length_reverse,
          Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using complete
      · have frameRun :=
          rawFrame_evalsInTime state value
            ((listBitEncoding bitstringEncoding).encode values)
            target.reverse [] [] []
            (natBitEncoding.encode offset)
        have compareRun :=
          differentWords_evalsInTime true
            value.reverse target.reverse
            ((listBitEncoding bitstringEncoding).encode values)
            [] [] (natBitEncoding.encode offset)
            (Or.inr (by
              intro hreverse
              apply hequal
              simpa using congrArg List.reverse hreverse))
        have incrementRun :=
          increment_evalsInTime
            (comparisonState
              (pairedEqual true value.reverse target.reverse))
            ((listBitEncoding bitstringEncoding).encode values)
            target.reverse []
            (natBitEncoding.encode offset)
        rw [successorBits_encodeNat offset] at incrementRun
        have tailRun :=
          induction (offset + 1) initialState
        have firstTwo :=
          StateTransition.EvalsToInTime.trans
            machine.step
            (frameScanTime value)
            (comparisonFailureTime
              value.reverse target.reverse 0)
            (cfg .listToken state
              ((listBitEncoding bitstringEncoding).encode
                (value :: values))
              target.reverse [] [] []
              (natBitEncoding.encode offset))
            (cfg .compareElement initialState
              ((listBitEncoding bitstringEncoding).encode values)
              target.reverse [] value.reverse []
              (natBitEncoding.encode offset))
            (some
              (cfg .increment
                (comparisonState
                  (pairedEqual true value.reverse target.reverse))
                ((listBitEncoding bitstringEncoding).encode values)
                target.reverse [] [] []
                (natBitEncoding.encode offset)))
            (by
              simpa only [listBitEncoding_encode_cons,
                framedListElement,
                bitstringEncoding_encode,
                List.append_nil] using frameRun)
            (by
              simpa [initialState, comparisonState] using
                compareRun)
        have firstThree :=
          StateTransition.EvalsToInTime.trans
            machine.step
            (frameScanTime value +
              comparisonFailureTime
                value.reverse target.reverse 0)
            (incrementTime (natBitEncoding.encode offset))
            (cfg .listToken state
              ((listBitEncoding bitstringEncoding).encode
                (value :: values))
              target.reverse [] [] []
              (natBitEncoding.encode offset))
            (cfg .increment
              (comparisonState
                (pairedEqual true value.reverse target.reverse))
              ((listBitEncoding bitstringEncoding).encode values)
              target.reverse [] [] []
              (natBitEncoding.encode offset))
            (some
              (cfg .listToken initialState
                ((listBitEncoding bitstringEncoding).encode values)
                target.reverse [] [] []
                (natBitEncoding.encode (offset + 1))))
            (by
              simpa [Nat.add_comm, Nat.add_left_comm,
                Nat.add_assoc] using firstTwo)
            incrementRun
        have complete :=
          StateTransition.EvalsToInTime.trans
            machine.step
            (frameScanTime value +
              comparisonFailureTime
                value.reverse target.reverse 0 +
              incrementTime (natBitEncoding.encode offset))
            (firstIndexScanTime target (offset + 1) values)
            (cfg .listToken state
              ((listBitEncoding bitstringEncoding).encode
                (value :: values))
              target.reverse [] [] []
              (natBitEncoding.encode offset))
            (cfg .listToken initialState
              ((listBitEncoding bitstringEncoding).encode values)
              target.reverse [] [] []
              (natBitEncoding.encode (offset + 1)))
            (some
              (Turing.haltList machine
                (natBitEncoding.encode
                  ((offset + 1) + values.idxOf target))))
            (by
              simpa [Nat.add_comm, Nat.add_left_comm,
                Nat.add_assoc] using firstThree)
            tailRun
        have hindex :
            (value :: values).idxOf target =
              (values.idxOf target).succ :=
          List.idxOf_cons_ne values hequal
        rw [hindex]
        simpa [firstIndexScanTime, hequal,
          Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using complete

end Undec.Core.Holant.Complexity.TM2FramedListFirstIndex
