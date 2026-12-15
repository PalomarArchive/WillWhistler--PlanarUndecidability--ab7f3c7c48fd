module

public import Undec.Core.Holant.Complexity.TM2.ThreadedListFold.Call

/-!
# One complete threaded fold entry

This module composes entry parsing, exact product reconstruction, the
client's declared bounded run, and replacement-state collection.  It is the
induction step for the complete list traversal.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2ThreadedListFold

open Turing

noncomputable section

variable {State Entry : Type}
variable {stateEncoding : BitEncoding State}
variable {entryEncoding : BitEncoding Entry}
variable {step : State × Entry → State}

variable (witness :
  StepWitness stateEncoding entryEncoding step)

/-- Exact declared cost of consuming one framed entry and replacing the
current state.  Only the embedded client portion is an upper bound. -/
def entryTime
    (state : State)
    (entry : Entry) : ℕ :=
  (TM2FramedList.payloadFrame
      (entryEncoding.encode entry)).length +
    ((entryEncoding.size entry + 1) + 1 +
      (stateEncoding.size state + 1)) +
    clientTime witness state entry +
    (stateEncoding.size
        (step (state, entry)) + 1)

/-- Consume one framed entry and install the client result as the next
reverse-stored state. -/
def entry_evalsInTime
    (buffer : OuterState)
    (state : State)
    (entry : Entry)
    (remaining output : List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .listToken) buffer
        (TM2FramedList.payloadFrame
            (entryEncoding.encode entry) ++ remaining)
        (stateEncoding.encode state).reverse
        [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (cfg witness (.inl .listToken) none remaining
          (stateEncoding.encode
            (step (state, entry))).reverse
          [] output
          (inner witness).initialState
          (emptyInnerStacks witness)))
      (entryTime witness state entry) := by
  have scan :=
    scanEntry_evalsInTime witness buffer
      (entryEncoding.encode entry)
      remaining
      (stateEncoding.encode state).reverse
      [] output
  have prepare :=
    prepareCall_evalsInTime witness (some false)
      (stateEncoding.encode state)
      (entryEncoding.encode entry) remaining output
  have invoke :=
    invoke_evalsInTime witness state entry
      remaining output
  have collect :=
    collect_evalsInTime witness none
      (stateEncoding.encode (step (state, entry)))
      remaining [] output
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step
      (TM2FramedList.payloadFrame
          (entryEncoding.encode entry)).length
      ((entryEncoding.size entry + 1) + 1 +
        (stateEncoding.size state + 1))
      (cfg witness (.inl .listToken) buffer
        (TM2FramedList.payloadFrame
            (entryEncoding.encode entry) ++ remaining)
        (stateEncoding.encode state).reverse
        [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (cfg witness (.inl .moveEntry) (some false)
        remaining
        (stateEncoding.encode state).reverse
        (entryEncoding.encode entry).reverse
        output (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (cfg witness (.inr (inner witness).main) none
          remaining [] [] output
          (inner witness).initialState
          (initInnerStacks witness
            (productFirstFrame
                (stateEncoding.encode state) ++
              entryEncoding.encode entry))))
      (by simpa using scan)
      prepare
  have firstThree :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step
      ((TM2FramedList.payloadFrame
          (entryEncoding.encode entry)).length +
        ((entryEncoding.size entry + 1) + 1 +
          (stateEncoding.size state + 1)))
      (clientTime witness state entry)
      (cfg witness (.inl .listToken) buffer
        (TM2FramedList.payloadFrame
            (entryEncoding.encode entry) ++ remaining)
        (stateEncoding.encode state).reverse
        [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (cfg witness (.inr (inner witness).main) none
        remaining [] [] output
        (inner witness).initialState
        (initInnerStacks witness
          (productFirstFrame
              (stateEncoding.encode state) ++
            entryEncoding.encode entry)))
      (some
        (cfg witness (.inl .collect) none remaining
          [] [] output
          (inner witness).initialState
          (haltInnerStacks witness
            (stateEncoding.encode
              (step (state, entry))))))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstTwo)
      invoke
  have complete :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step
      ((TM2FramedList.payloadFrame
          (entryEncoding.encode entry)).length +
        ((entryEncoding.size entry + 1) + 1 +
          (stateEncoding.size state + 1)) +
        clientTime witness state entry)
      (stateEncoding.size
          (step (state, entry)) + 1)
      (cfg witness (.inl .listToken) buffer
        (TM2FramedList.payloadFrame
            (entryEncoding.encode entry) ++ remaining)
        (stateEncoding.encode state).reverse
        [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (cfg witness (.inl .collect) none remaining
        [] [] output
        (inner witness).initialState
        (haltInnerStacks witness
          (stateEncoding.encode
            (step (state, entry)))))
      (some
        (cfg witness (.inl .listToken) none remaining
          (stateEncoding.encode
            (step (state, entry))).reverse
          [] output
          (inner witness).initialState
          (emptyInnerStacks witness)))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstThree)
      (by simpa [BitEncoding.size] using collect)
  simpa [entryTime,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

end

end Undec.Core.Holant.Complexity.TM2ThreadedListFold
