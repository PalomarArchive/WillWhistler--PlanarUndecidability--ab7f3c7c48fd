module

public import Undec.Core.Holant.Complexity.TM2.ThreadedListFold.Parse

/-!
# Client-call preparation for threaded framed-list folds

The parsed entry is restored onto the client input stack.  The current
state is then consumed while constructing the doubled first frame of the
client's product input.  Consumption is intentional: the client's result
replaces that state.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2ThreadedListFold

open Turing
open Undec.Core.Holant.Complexity.TM2Run

noncomputable section

variable {State Entry : Type}
variable {stateEncoding : BitEncoding State}
variable {entryEncoding : BitEncoding Entry}
variable {step : State × Entry → State}

variable (witness :
  StepWitness stateEncoding entryEncoding step)

/-- Reverse the parsed entry payload onto the client input stack. -/
def moveEntry_evalsInTime
    (buffer : OuterState)
    (stored input stateReverse output innerInput :
      List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .moveEntry) buffer input
        stateReverse stored output
        (inner witness).initialState
        (initInnerStacks witness innerInput))
      (some
        (cfg witness (.inl .pushDelimiter) none input
          stateReverse [] output
          (inner witness).initialState
          (initInnerStacks witness
            (stored.reverse ++ innerInput))))
      (stored.length + 1) := by
  induction stored generalizing buffer innerInput with
  | nil =>
      simpa using
        (evalsToInTime_one (machine witness).step
          (step_moveEntry_nil witness buffer input
            stateReverse output innerInput))
  | cons bit stored induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            (machine witness).step
            (cfg witness (.inl .moveEntry) buffer input
              stateReverse (bit :: stored) output
              (inner witness).initialState
              (initInnerStacks witness innerInput))
            (some
              (cfg witness (.inl .moveEntry) (some bit)
                input stateReverse stored output
                (inner witness).initialState
                (initInnerStacks witness
                  (bit :: innerInput))))
            1 :=
        evalsToInTime_one (machine witness).step
          (step_moveEntry_cons witness buffer bit stored
            input stateReverse output innerInput)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine witness).step 1
          (stored.length + 1)
          (cfg witness (.inl .moveEntry) buffer input
            stateReverse (bit :: stored) output
            (inner witness).initialState
            (initInnerStacks witness innerInput))
          (cfg witness (.inl .moveEntry) (some bit)
            input stateReverse stored output
            (inner witness).initialState
            (initInnerStacks witness
              (bit :: innerInput)))
          (some
            (cfg witness (.inl .pushDelimiter) none input
              stateReverse [] output
              (inner witness).initialState
              (initInnerStacks witness
                (stored.reverse ++
                  bit :: innerInput))))
          firstStep
          (induction (some bit)
            (bit :: innerInput))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

/-- Consume the reverse-stored state while building its doubled first
component frame, then enter the client main label. -/
def buildState_evalsInTime
    (buffer : OuterState)
    (stored input output innerInput : List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .buildState) buffer input
        stored [] output
        (inner witness).initialState
        (initInnerStacks witness innerInput))
      (some
        (cfg witness (.inr (inner witness).main) none
          input [] [] output
          (inner witness).initialState
          (initInnerStacks witness
            (framedListPayload stored.reverse ++
              innerInput))))
      (stored.length + 1) := by
  induction stored generalizing buffer innerInput with
  | nil =>
      simpa using
        (evalsToInTime_one (machine witness).step
          (step_buildState_nil witness buffer
            input output innerInput))
  | cons bit stored induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            (machine witness).step
            (cfg witness (.inl .buildState) buffer input
              (bit :: stored) [] output
              (inner witness).initialState
              (initInnerStacks witness innerInput))
            (some
              (cfg witness (.inl .buildState) (some bit)
                input stored [] output
                (inner witness).initialState
                (initInnerStacks witness
                  (false :: bit :: innerInput))))
            1 :=
        evalsToInTime_one (machine witness).step
          (step_buildState_cons witness buffer bit
            stored input output innerInput)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine witness).step 1
          (stored.length + 1)
          (cfg witness (.inl .buildState) buffer input
            (bit :: stored) [] output
            (inner witness).initialState
            (initInnerStacks witness innerInput))
          (cfg witness (.inl .buildState) (some bit)
            input stored [] output
            (inner witness).initialState
            (initInnerStacks witness
              (false :: bit :: innerInput)))
          (some
            (cfg witness (.inr (inner witness).main) none
              input [] [] output
              (inner witness).initialState
              (initInnerStacks witness
                (framedListPayload stored.reverse ++
                  false :: bit :: innerInput))))
          firstStep
          (induction (some bit)
            (false :: bit :: innerInput))
      convert complete using 1 <;>
        simp [List.reverse_cons, framedListPayload_append,
          List.append_assoc]

/-- Prepare exactly the standard product input consumed by the client. -/
def prepareCall_evalsInTime
    (buffer : OuterState)
    (stateWord entryWord input output : List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .moveEntry) buffer input
        stateWord.reverse entryWord.reverse output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (cfg witness (.inr (inner witness).main) none input
          [] [] output
          (inner witness).initialState
          (initInnerStacks witness
            (productFirstFrame stateWord ++
              entryWord))))
      ((entryWord.length + 1) + 1 +
        (stateWord.length + 1)) := by
  have move :=
    moveEntry_evalsInTime witness buffer
      entryWord.reverse input stateWord.reverse
      output []
  have delimiter :
      StateTransition.EvalsToInTime
        (machine witness).step
        (cfg witness (.inl .pushDelimiter) none input
          stateWord.reverse [] output
          (inner witness).initialState
          (initInnerStacks witness entryWord))
        (some
          (cfg witness (.inl .buildState) none input
            stateWord.reverse [] output
            (inner witness).initialState
            (initInnerStacks witness
              (true :: entryWord))))
        1 :=
    evalsToInTime_one (machine witness).step
      (step_pushDelimiter witness none input
        stateWord.reverse output entryWord)
  have build :=
    buildState_evalsInTime witness none
      stateWord.reverse input output
      (true :: entryWord)
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step
      (entryWord.reverse.length + 1) 1
      (cfg witness (.inl .moveEntry) buffer input
        stateWord.reverse entryWord.reverse output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (cfg witness (.inl .pushDelimiter) none input
        stateWord.reverse [] output
        (inner witness).initialState
        (initInnerStacks witness entryWord))
      (some
        (cfg witness (.inl .buildState) none input
          stateWord.reverse [] output
          (inner witness).initialState
          (initInnerStacks witness
            (true :: entryWord))))
      (by simpa using move)
      delimiter
  have complete :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step
      ((entryWord.reverse.length + 1) + 1)
      (stateWord.reverse.length + 1)
      (cfg witness (.inl .moveEntry) buffer input
        stateWord.reverse entryWord.reverse output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (cfg witness (.inl .buildState) none input
        stateWord.reverse [] output
        (inner witness).initialState
        (initInnerStacks witness
          (true :: entryWord)))
      (some
        (cfg witness (.inr (inner witness).main) none
          input [] [] output
          (inner witness).initialState
          (initInnerStacks witness
            (framedListPayload stateWord ++
              true :: entryWord))))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstTwo)
      (by simpa using build)
  simpa [productFirstFrame_eq_payload_append,
    List.append_assoc, Nat.add_comm,
    Nat.add_left_comm, Nat.add_assoc] using complete

end

end Undec.Core.Holant.Complexity.TM2ThreadedListFold
