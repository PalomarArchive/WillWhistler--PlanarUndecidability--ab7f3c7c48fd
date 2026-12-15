module

public import Undec.Core.Holant.Complexity.TM2.FramedListLength.Increment

/-!
# Exact physical scan for framed-list length

The recursive run follows the encoded list itself.  One element phase
consumes its opaque payload tokens and `10` separator, then invokes the
in-place counter kernel once.  The final `11` token halts.  An offset
parameter makes the induction state its exact canonical counter word while
remaining independent of the element type.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2FramedListLength

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- Exact time for one framed element at the given current count. -/
def elementTime
    (payload : List Bool)
    (count : ℕ) : ℕ :=
  (framedListPayload payload).length + 2 +
    incrementTime (natBitEncoding.encode count)

/-- Scan one raw opaque payload frame and increment a canonical counter
exactly once. -/
def rawFrame_evalsInTime
    (buffer : State)
    (payload remaining : List Bool)
    (count : ℕ) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .token buffer
        (framedListPayload payload ++
          [true, false] ++ remaining)
        [] (natBitEncoding.encode count))
      (some
        (cfg .token none remaining []
          (natBitEncoding.encode (count + 1))))
      (elementTime payload count) := by
  induction payload generalizing buffer with
  | nil =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .token buffer
              (true :: false :: remaining)
              [] (natBitEncoding.encode count))
            (some
              (cfg .control (some true)
                (false :: remaining)
                [] (natBitEncoding.encode count)))
            1 :=
        evalsToInTime_one machine.step
          (step_token_control buffer false
            remaining []
            (natBitEncoding.encode count))
      have secondStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .control (some true)
              (false :: remaining)
              [] (natBitEncoding.encode count))
            (some
              (cfg .increment (some false)
                remaining []
                (natBitEncoding.encode count)))
            1 :=
        evalsToInTime_one machine.step
          (step_separator (some true)
            remaining []
            (natBitEncoding.encode count))
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg .token buffer
            (true :: false :: remaining)
            [] (natBitEncoding.encode count))
          (cfg .control (some true)
            (false :: remaining)
            [] (natBitEncoding.encode count))
          (some
            (cfg .increment (some false)
              remaining []
              (natBitEncoding.encode count)))
          firstStep secondStep
      have incrementRun :=
        increment_evalsInTime
          (some false) remaining []
          (natBitEncoding.encode count)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 2
          (incrementTime
            (natBitEncoding.encode count))
          (cfg .token buffer
            (true :: false :: remaining)
            [] (natBitEncoding.encode count))
          (cfg .increment (some false)
            remaining []
            (natBitEncoding.encode count))
          (some
            (cfg .token none remaining []
              (successorBits
                (natBitEncoding.encode count))))
          (by simpa using firstTwo)
          (by simpa using incrementRun)
      rw [successorBits_encodeNat count] at complete
      simpa [elementTime,
        Nat.add_comm, Nat.add_left_comm,
        Nat.add_assoc] using complete
  | cons bit payload induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .token buffer
              (framedListPayload (bit :: payload) ++
                [true, false] ++ remaining)
              [] (natBitEncoding.encode count))
            (some
              (cfg .payload (some false)
                (bit ::
                  (framedListPayload payload ++
                    [true, false] ++ remaining))
                [] (natBitEncoding.encode count)))
            1 :=
        evalsToInTime_one machine.step
          (by
            simpa [List.append_assoc] using
              (step_token_payload buffer bit
                (framedListPayload payload ++
                  [true, false] ++ remaining)
                [] (natBitEncoding.encode count)))
      have secondStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .payload (some false)
              (bit ::
                (framedListPayload payload ++
                  [true, false] ++ remaining))
              [] (natBitEncoding.encode count))
            (some
              (cfg .token (some bit)
                (framedListPayload payload ++
                  [true, false] ++ remaining)
                [] (natBitEncoding.encode count)))
            1 :=
        evalsToInTime_one machine.step
          (step_payload (some false) bit
            (framedListPayload payload ++
              [true, false] ++ remaining)
            [] (natBitEncoding.encode count))
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg .token buffer
            (framedListPayload (bit :: payload) ++
              [true, false] ++ remaining)
            [] (natBitEncoding.encode count))
          (cfg .payload (some false)
            (bit ::
              (framedListPayload payload ++
                [true, false] ++ remaining))
            [] (natBitEncoding.encode count))
          (some
            (cfg .token (some bit)
              (framedListPayload payload ++
                [true, false] ++ remaining)
              [] (natBitEncoding.encode count)))
          firstStep secondStep
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 2
          (elementTime payload count)
          (cfg .token buffer
            (framedListPayload (bit :: payload) ++
              [true, false] ++ remaining)
            [] (natBitEncoding.encode count))
          (cfg .token (some bit)
            (framedListPayload payload ++
              [true, false] ++ remaining)
            [] (natBitEncoding.encode count))
          (some
            (cfg .token none remaining []
              (natBitEncoding.encode (count + 1))))
          (by simpa using firstTwo)
          (induction (some bit))
      convert complete using 1
      simp [elementTime]
      omega

/-- Scan one semantic element frame without inspecting the element. -/
def element_evalsInTime
    {α : Type*}
    (encoding : BitEncoding α)
    (buffer : State)
    (value : α)
    (remaining : List Bool)
    (count : ℕ) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .token buffer
        (framedListElement encoding value ++ remaining)
        [] (natBitEncoding.encode count))
      (some
        (cfg .token none remaining []
          (natBitEncoding.encode (count + 1))))
      (elementTime (encoding.encode value) count) := by
  simpa [framedListElement,
    List.append_assoc] using
      (rawFrame_evalsInTime buffer
        (encoding.encode value) remaining count)

/-- The final `11` token halts in exactly two physical scan
transitions. -/
def finish_evalsInTime
    (buffer : State)
    (count : ℕ) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .token buffer [true, true] []
        (natBitEncoding.encode count))
      (some
        (Turing.haltList machine
          (natBitEncoding.encode count)))
      2 := by
  have firstStep :
      StateTransition.EvalsToInTime
        machine.step
        (cfg .token buffer [true, true] []
          (natBitEncoding.encode count))
        (some
          (cfg .control (some true) [true] []
            (natBitEncoding.encode count)))
        1 :=
    evalsToInTime_one machine.step
      (step_token_control buffer true [] []
        (natBitEncoding.encode count))
  have secondStep :
      StateTransition.EvalsToInTime
        machine.step
        (cfg .control (some true) [true] []
          (natBitEncoding.encode count))
        (some
          (Turing.haltList machine
            (natBitEncoding.encode count)))
        1 :=
    evalsToInTime_one machine.step
      (step_finish (some true)
        (natBitEncoding.encode count))
  simpa using
    StateTransition.EvalsToInTime.trans
      machine.step 1 1
      (cfg .token buffer [true, true] []
        (natBitEncoding.encode count))
      (cfg .control (some true) [true] []
        (natBitEncoding.encode count))
      (some
        (Turing.haltList machine
          (natBitEncoding.encode count)))
      firstStep secondStep

/-- Exact recursive runtime from a canonical starting count. -/
def listLengthTime {α : Type*}
    (encoding : BitEncoding α)
    (offset : ℕ) :
    List α → ℕ
  | [] => 2
  | value :: values =>
      elementTime (encoding.encode value) offset +
        listLengthTime encoding (offset + 1) values

/-- A canonical framed list is scanned once and its physical element count
is added to the canonical starting counter. -/
def list_evalsInTime
    {α : Type*}
    (encoding : BitEncoding α)
    (values : List α)
    (offset : ℕ)
    (buffer : State) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .token buffer
        ((listBitEncoding encoding).encode values)
        [] (natBitEncoding.encode offset))
      (some
        (Turing.haltList machine
          (natBitEncoding.encode
            (offset + values.length))))
      (listLengthTime encoding offset values) := by
  induction values generalizing offset buffer with
  | nil =>
      simpa [listLengthTime,
        listBitEncoding_encode_nil] using
        (finish_evalsInTime buffer offset)
  | cons value values induction =>
      have firstRun :=
        element_evalsInTime encoding buffer value
          ((listBitEncoding encoding).encode values)
          offset
      have tailRun :=
        induction (offset + 1) none
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step
          (elementTime
            (encoding.encode value) offset)
          (listLengthTime encoding
            (offset + 1) values)
          (cfg .token buffer
            ((listBitEncoding encoding).encode
              (value :: values))
            [] (natBitEncoding.encode offset))
          (cfg .token none
            ((listBitEncoding encoding).encode values)
            []
            (natBitEncoding.encode (offset + 1)))
          (some
            (Turing.haltList machine
              (natBitEncoding.encode
                ((offset + 1) + values.length))))
          (by
            simpa only
              [listBitEncoding_encode_cons] using
                firstRun)
          tailRun
      simpa [listLengthTime, List.length_cons,
        Nat.add_comm, Nat.add_left_comm,
        Nat.add_assoc] using complete

/-- Complete standard exact run from the empty zero word. -/
def length_evalsInTime
    {α : Type*}
    (encoding : BitEncoding α)
    (values : List α) :
    StateTransition.EvalsToInTime
      machine.step
      (Turing.initList machine
        ((inputEncoding encoding).encode values))
      (some
        (Turing.haltList machine
          (outputEncoding.encode
            (lengthValues values))))
      (listLengthTime encoding 0 values) := by
  rw [initList_eq_cfg]
  have run :=
    list_evalsInTime encoding values 0 none
  rw [show natBitEncoding.encode 0 = [] from rfl] at run
  simpa [inputEncoding, outputEncoding,
    lengthValues] using
      run

end Undec.Core.Holant.Complexity.TM2FramedListLength
