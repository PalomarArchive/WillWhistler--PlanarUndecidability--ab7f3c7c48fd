module

public import Undec.Core.Holant.Complexity.TM2.ThreadedListFold.Entry

/-!
# Complete threaded framed-list fold run

The recursive run carries the semantic state in its induction hypothesis:
after each physical frame, the client result is exactly the state used for
the remaining suffix.  The final phase emits that state as the machine's
unwrapped standard output.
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

/-- Declared recursive caller cost before the final list token. -/
def foldScanTime
    (state : State) :
    List Entry → ℕ
  | [] => 0
  | entry :: entries =>
      entryTime witness state entry +
        foldScanTime
          (step (state, entry)) entries

/-- The scanner preserves its incoming buffer only for an empty list. -/
def foldFinalBuffer
    (buffer : OuterState) :
    List Entry → OuterState
  | [] => buffer
  | _ :: _ => none

@[simp]
theorem foldFinalBuffer_none
    (entries : List Entry) :
    foldFinalBuffer none entries = none := by
  cases entries <;> rfl

/-- Recursively consume every framed entry while threading the represented
state, leaving the final `11` token to the finishing phase. -/
def scanFold_evalsInTime
    (buffer : OuterState)
    (state : State)
    (entries : List Entry)
    (output : List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .listToken) buffer
        (framedListBody entryEncoding entries ++
          [true, true])
        (stateEncoding.encode state).reverse
        [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (cfg witness (.inl .listToken)
          (foldFinalBuffer buffer entries)
          [true, true]
          (stateEncoding.encode
            (stateAfter step state entries)).reverse
          [] output
          (inner witness).initialState
          (emptyInnerStacks witness)))
      (foldScanTime witness state entries) := by
  induction entries generalizing buffer state with
  | nil =>
      simpa [foldScanTime, foldFinalBuffer] using
        (StateTransition.EvalsToInTime.refl
          (machine witness).step
          (cfg witness (.inl .listToken) buffer
            [true, true]
            (stateEncoding.encode state).reverse
            [] output
            (inner witness).initialState
            (emptyInnerStacks witness)))
  | cons entry entries induction =>
      have first :=
        entry_evalsInTime witness buffer state entry
          (framedListBody entryEncoding entries ++
            [true, true])
          output
      have tail :=
        induction none (step (state, entry))
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine witness).step
          (entryTime witness state entry)
          (foldScanTime witness
            (step (state, entry)) entries)
          (cfg witness (.inl .listToken) buffer
            (framedListBody entryEncoding
                (entry :: entries) ++ [true, true])
            (stateEncoding.encode state).reverse
            [] output
            (inner witness).initialState
            (emptyInnerStacks witness))
          (cfg witness (.inl .listToken) none
            (framedListBody entryEncoding entries ++
              [true, true])
            (stateEncoding.encode
              (step (state, entry))).reverse
            [] output
            (inner witness).initialState
            (emptyInnerStacks witness))
          (some
            (cfg witness (.inl .listToken) none
              [true, true]
              (stateEncoding.encode
                (stateAfter step
                  (step (state, entry))
                  entries)).reverse
              [] output
              (inner witness).initialState
              (emptyInnerStacks witness)))
          (by
            simpa [TM2FramedList.payloadFrame,
              framedListElement,
              List.append_assoc] using first)
          (by simpa using tail)
      simpa [foldScanTime, foldFinalBuffer,
        stateAfter, Nat.add_comm] using complete

/-- Emit a reverse-stored word to the standard output stack. -/
def emitState_evalsInTime
    (buffer : OuterState)
    (stored output : List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .emitState) buffer []
        stored [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (Turing.haltList (machine witness)
          (stored.reverse ++ output)))
      (stored.length + 1) := by
  induction stored generalizing buffer output with
  | nil =>
      simpa using
        (evalsToInTime_one (machine witness).step
          (step_emitState_nil witness buffer output))
  | cons bit stored induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            (machine witness).step
            (cfg witness (.inl .emitState) buffer []
              (bit :: stored) [] output
              (inner witness).initialState
              (emptyInnerStacks witness))
            (some
              (cfg witness (.inl .emitState) (some bit) []
                stored [] (bit :: output)
                (inner witness).initialState
                (emptyInnerStacks witness)))
            1 :=
        evalsToInTime_one (machine witness).step
          (step_emitState_cons witness buffer bit
            stored output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine witness).step 1
          (stored.length + 1)
          (cfg witness (.inl .emitState) buffer []
            (bit :: stored) [] output
            (inner witness).initialState
            (emptyInnerStacks witness))
          (cfg witness (.inl .emitState) (some bit) []
            stored [] (bit :: output)
            (inner witness).initialState
            (emptyInnerStacks witness))
          (some
            (Turing.haltList (machine witness)
              (stored.reverse ++ bit :: output)))
          firstStep
          (induction (some bit) (bit :: output))
      convert complete using 1
      · simp [List.reverse_cons,
          List.append_assoc]

/-- Consume the final `11` token and emit the final state word. -/
def finishFold_evalsInTime
    (buffer : OuterState)
    (stateWord output : List Bool) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (cfg witness (.inl .listToken) buffer [true, true]
        stateWord.reverse [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (Turing.haltList (machine witness)
          (stateWord ++ output)))
      (stateWord.length + 3) := by
  have token :
      StateTransition.EvalsToInTime
        (machine witness).step
        (cfg witness (.inl .listToken) buffer [true, true]
          stateWord.reverse [] output
          (inner witness).initialState
          (emptyInnerStacks witness))
        (some
          (cfg witness (.inl .listControl) (some true)
            [true] stateWord.reverse [] output
            (inner witness).initialState
            (emptyInnerStacks witness)))
        1 :=
    evalsToInTime_one (machine witness).step
      (step_listToken_control witness buffer true []
        stateWord.reverse [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
  have control :
      StateTransition.EvalsToInTime
        (machine witness).step
        (cfg witness (.inl .listControl) (some true)
          [true] stateWord.reverse [] output
          (inner witness).initialState
          (emptyInnerStacks witness))
        (some
          (cfg witness (.inl .emitState) (some true)
            [] stateWord.reverse [] output
            (inner witness).initialState
            (emptyInnerStacks witness)))
        1 :=
    evalsToInTime_one (machine witness).step
      (step_listControl_finish witness
        (some true) stateWord.reverse output)
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step 1 1
      (cfg witness (.inl .listToken) buffer [true, true]
        stateWord.reverse [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (cfg witness (.inl .listControl) (some true)
        [true] stateWord.reverse [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (cfg witness (.inl .emitState) (some true)
          [] stateWord.reverse [] output
          (inner witness).initialState
          (emptyInnerStacks witness)))
      token control
  have emitted :=
    emitState_evalsInTime witness
      (some true) stateWord.reverse output
  have complete :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step 2
      (stateWord.reverse.length + 1)
      (cfg witness (.inl .listToken) buffer [true, true]
        stateWord.reverse [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (cfg witness (.inl .emitState) (some true)
        [] stateWord.reverse [] output
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (Turing.haltList (machine witness)
          (stateWord ++ output)))
      (by simpa using firstTwo)
      (by simpa using emitted)
  simpa [Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

/-- Complete declared cost of the standard threaded fold. -/
def foldRunTime
    (initial : State)
    (entries : List Entry) : ℕ :=
  (2 * stateEncoding.size initial + 1) +
    foldScanTime witness initial entries +
    (stateEncoding.size
      (stateAfter step initial entries) + 3)

/-- Complete standard initial-to-halt run under the public product/list
encoding. -/
def foldWords_evalsInTime
    (initial : State)
    (entries : List Entry) :
    StateTransition.EvalsToInTime
      (machine witness).step
      (Turing.initList (machine witness)
        ((inputEncoding stateEncoding
            entryEncoding).encode
          (initial, entries)))
      (some
        (Turing.haltList (machine witness)
          (stateEncoding.encode
            (foldWords step (initial, entries)))))
      (foldRunTime witness initial entries) := by
  rw [initList_eq_cfg]
  have firstScan :=
    scanFirst_evalsInTime witness none
      (stateEncoding.encode initial)
      ((listBitEncoding entryEncoding).encode entries)
      [] []
  have listScan :=
    scanFold_evalsInTime witness (some true)
      initial entries []
  have finish :=
    finishFold_evalsInTime witness
      (foldFinalBuffer (some true) entries)
      (stateEncoding.encode
        (stateAfter step initial entries))
      []
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step
      (2 * stateEncoding.size initial + 1)
      (foldScanTime witness initial entries)
      (cfg witness (.inl .firstToken) none
        (productFirstFrame
            (stateEncoding.encode initial) ++
          (listBitEncoding entryEncoding).encode entries)
        [] [] []
        (inner witness).initialState
        (emptyInnerStacks witness))
      (cfg witness (.inl .listToken) (some true)
        ((listBitEncoding entryEncoding).encode entries)
        (stateEncoding.encode initial).reverse
        [] []
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (cfg witness (.inl .listToken)
          (foldFinalBuffer (some true) entries)
          [true, true]
          (stateEncoding.encode
            (stateAfter step initial entries)).reverse
          [] []
          (inner witness).initialState
          (emptyInnerStacks witness)))
      (by
        simpa [BitEncoding.size] using firstScan)
      (by
        simpa [listBitEncoding_encode_eq_body] using
          listScan)
  have complete :=
    StateTransition.EvalsToInTime.trans
      (machine witness).step
      ((2 * stateEncoding.size initial + 1) +
        foldScanTime witness initial entries)
      (stateEncoding.size
          (stateAfter step initial entries) + 3)
      (cfg witness (.inl .firstToken) none
        (productFirstFrame
            (stateEncoding.encode initial) ++
          (listBitEncoding entryEncoding).encode entries)
        [] [] []
        (inner witness).initialState
        (emptyInnerStacks witness))
      (cfg witness (.inl .listToken)
        (foldFinalBuffer (some true) entries)
        [true, true]
        (stateEncoding.encode
          (stateAfter step initial entries)).reverse
        [] []
        (inner witness).initialState
        (emptyInnerStacks witness))
      (some
        (Turing.haltList (machine witness)
          (stateEncoding.encode
            (stateAfter step initial entries))))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstTwo)
      (by
        simpa [BitEncoding.size] using finish)
  simpa [inputEncoding, prodBitEncoding_encode,
    listBitEncoding_encode_eq_body,
    BitEncoding.size, foldRunTime,
    foldWords_eq_stateAfter,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

end

end Undec.Core.Holant.Complexity.TM2ThreadedListFold
