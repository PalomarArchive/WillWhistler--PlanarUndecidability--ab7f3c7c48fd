module

public import Undec.Core.Holant.Complexity.TM2.FramedListSelectErase.Scan

/-!
# Exact output emission for framed-list select/erase

The scan phase leaves reverse storage for the optional selected word and
the erased list body.  This module proves that the finite emitter:

1. clears any residual out-of-range index;
2. restores the erased body before a unique `11` terminator; and
3. frames the optional word as the first component of the output product.

The endpoint is the literal standard halt with every private stack empty.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2FramedListSelectErase

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- Product first-component framing is the shared doubled payload followed
by its single delimiter. -/
theorem productFirstFrame_eq_framedListPayload
    (bits : List Bool) :
    productFirstFrame bits =
      framedListPayload bits ++ [true] := by
  induction bits with
  | nil =>
      rfl
  | cons bit bits induction =>
      simp [productFirstFrame, framedListPayload, induction]

/-- Discard every residual out-of-range index bit before public output
emission. -/
def clearIndex_evalsInTime
    (buffer : State)
    (index borrow selectedReverse erasedReverse output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .clearIndex buffer [] [] index borrow
        selectedReverse erasedReverse output)
      (some
        (cfg .emitErased none [] [] [] borrow
          selectedReverse erasedReverse output))
      (index.length + 1) := by
  induction index generalizing buffer with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_clearIndex_nil buffer borrow
            selectedReverse erasedReverse output))
  | cons bit index induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .clearIndex buffer [] []
              (bit :: index) borrow selectedReverse
              erasedReverse output)
            (some
              (cfg .clearIndex (some bit) [] []
                index borrow selectedReverse erasedReverse output))
            1 :=
        evalsToInTime_one machine.step
          (step_clearIndex_cons buffer bit index borrow
            selectedReverse erasedReverse output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (index.length + 1)
          (cfg .clearIndex buffer [] []
            (bit :: index) borrow selectedReverse
            erasedReverse output)
          (cfg .clearIndex (some bit) [] []
            index borrow selectedReverse erasedReverse output)
          (some
            (cfg .emitErased none [] [] [] borrow
              selectedReverse erasedReverse output))
          firstStep
          (induction (some bit))
      convert complete using 1 <;> simp

/-- Restore a reversed erased-body word and prepend the product delimiter
in front of the supplied output suffix. -/
def emitErased_evalsInTime
    (buffer : State)
    (selectedReverse erasedReverse output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .emitErased buffer [] [] [] []
        selectedReverse erasedReverse output)
      (some
        (cfg .emitSelected none [] [] [] []
          selectedReverse []
          (true :: erasedReverse.reverse ++ output)))
      (erasedReverse.length + 1) := by
  induction erasedReverse generalizing buffer output with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_emitErased_nil buffer [] []
            selectedReverse output))
  | cons bit erasedReverse induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .emitErased buffer [] [] [] []
              selectedReverse (bit :: erasedReverse) output)
            (some
              (cfg .emitErased (some bit) [] [] [] []
                selectedReverse erasedReverse (bit :: output)))
            1 :=
        evalsToInTime_one machine.step
          (step_emitErased_cons buffer bit erasedReverse
            [] [] selectedReverse output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (erasedReverse.length + 1)
          (cfg .emitErased buffer [] [] [] []
            selectedReverse (bit :: erasedReverse) output)
          (cfg .emitErased (some bit) [] [] [] []
            selectedReverse erasedReverse (bit :: output))
          (some
            (cfg .emitSelected none [] [] [] []
              selectedReverse []
              (true :: erasedReverse.reverse ++ bit :: output)))
          firstStep
          (induction (some bit) (bit :: output))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

/-- Emit doubled product payload tokens from a reversed selected word and
halt with every private stack empty. -/
def emitSelected_evalsInTime
    (buffer : State)
    (selectedReverse output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .emitSelected buffer [] [] [] []
        selectedReverse [] output)
      (some
        (Turing.haltList machine
          (framedListPayload selectedReverse.reverse ++ output)))
      (selectedReverse.length + 1) := by
  induction selectedReverse generalizing buffer output with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_emitSelected_nil buffer output))
  | cons bit selectedReverse induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .emitSelected buffer [] [] [] []
              (bit :: selectedReverse) [] output)
            (some
              (cfg .emitSelected (some bit) [] [] [] []
                selectedReverse [] (false :: bit :: output)))
            1 :=
        evalsToInTime_one machine.step
          (step_emitSelected_cons buffer bit selectedReverse
            [] [] output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (selectedReverse.length + 1)
          (cfg .emitSelected buffer [] [] [] []
            (bit :: selectedReverse) [] output)
          (cfg .emitSelected (some bit) [] [] [] []
            selectedReverse [] (false :: bit :: output))
          (some
            (Turing.haltList machine
              (framedListPayload selectedReverse.reverse ++
                false :: bit :: output)))
          firstStep
          (induction (some bit) (false :: bit :: output))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

/-- Complete common emitter after the branch-specific beginning step has
seeded the selected word and erased-list terminator. -/
def finishStorage_evalsInTime
    (buffer : State)
    (index selectedWord erasedBody : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .clearIndex buffer [] [] index []
        selectedWord.reverse erasedBody.reverse
        [true, true])
      (some
        (Turing.haltList machine
          (productFirstFrame selectedWord ++
            erasedBody ++ [true, true])))
      (index.length + selectedWord.length +
        erasedBody.length + 3) := by
  have clearRun :=
    clearIndex_evalsInTime buffer index []
      selectedWord.reverse erasedBody.reverse [true, true]
  have erasedRun :=
    emitErased_evalsInTime none
      selectedWord.reverse erasedBody.reverse [true, true]
  have selectedRun :=
    emitSelected_evalsInTime none selectedWord.reverse
      (true :: erasedBody.reverse.reverse ++ [true, true])
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (index.length + 1)
      (erasedBody.reverse.length + 1)
      (cfg .clearIndex buffer [] [] index []
        selectedWord.reverse erasedBody.reverse [true, true])
      (cfg .emitErased none [] [] [] []
        selectedWord.reverse erasedBody.reverse [true, true])
      (some
        (cfg .emitSelected none [] [] [] []
          selectedWord.reverse []
          (true :: erasedBody.reverse.reverse ++ [true, true])))
      clearRun erasedRun
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      ((index.length + 1) +
        (erasedBody.reverse.length + 1))
      (selectedWord.reverse.length + 1)
      (cfg .clearIndex buffer [] [] index []
        selectedWord.reverse erasedBody.reverse [true, true])
      (cfg .emitSelected none [] [] [] []
        selectedWord.reverse []
        (true :: erasedBody.reverse.reverse ++ [true, true]))
      (some
        (Turing.haltList machine
          (framedListPayload selectedWord.reverse.reverse ++
            (true :: erasedBody.reverse.reverse ++ [true, true]))))
      (by
        simpa [Nat.add_comm] using firstTwo)
      selectedRun
  rw [productFirstFrame_eq_framedListPayload]
  convert complete using 1
  · simp [List.append_assoc]
  · simp
    omega

/-- Present-selection output from the scan boundary to the standard halt. -/
def beginSome_evalsInTime
    (buffer : State)
    (selectedWord erasedBody : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .beginSome buffer [] [] [] []
        selectedWord.reverse erasedBody.reverse [])
      (some
        (Turing.haltList machine
          (productFirstFrame selectedWord ++
            erasedBody ++ [true, true])))
      (selectedWord.length + erasedBody.length + 4) := by
  have firstStep :
      StateTransition.EvalsToInTime
        machine.step
        (cfg .beginSome buffer [] [] [] []
          selectedWord.reverse erasedBody.reverse [])
        (some
          (cfg .clearIndex buffer [] [] [] []
            selectedWord.reverse erasedBody.reverse
            [true, true]))
        1 :=
    evalsToInTime_one machine.step
      (step_beginSome buffer [] []
        selectedWord.reverse erasedBody.reverse [])
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step 1
      (selectedWord.length + erasedBody.length + 3)
      (cfg .beginSome buffer [] [] [] []
        selectedWord.reverse erasedBody.reverse [])
      (cfg .clearIndex buffer [] [] [] []
        selectedWord.reverse erasedBody.reverse [true, true])
      (some
        (Turing.haltList machine
          (productFirstFrame selectedWord ++
            erasedBody ++ [true, true])))
      firstStep
      (by
        simpa using
          (finishStorage_evalsInTime buffer []
            selectedWord erasedBody))
  simpa [Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

/-- Absent-selection output clears the residual index and emits the
canonical one-bit `none` word. -/
def beginNone_evalsInTime
    (buffer : State)
    (index erasedBody : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .beginNone buffer [] [] index [] []
        erasedBody.reverse [])
      (some
        (Turing.haltList machine
          (productFirstFrame [false] ++
            erasedBody ++ [true, true])))
      (index.length + erasedBody.length + 5) := by
  have firstStep :
      StateTransition.EvalsToInTime
        machine.step
        (cfg .beginNone buffer [] [] index [] []
          erasedBody.reverse [])
        (some
          (cfg .clearIndex buffer [] [] index []
            [false] erasedBody.reverse [true, true]))
        1 :=
    evalsToInTime_one machine.step
      (step_beginNone buffer index []
        erasedBody.reverse [])
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step 1
      (index.length + [false].length +
        erasedBody.length + 3)
      (cfg .beginNone buffer [] [] index [] []
        erasedBody.reverse [])
      (cfg .clearIndex buffer [] [] index []
        [false] erasedBody.reverse [true, true])
      (some
        (Turing.haltList machine
          (productFirstFrame [false] ++
            erasedBody ++ [true, true])))
      firstStep
      (by
        simpa using
          (finishStorage_evalsInTime buffer index
            [false] erasedBody))
  simpa [Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

end Undec.Core.Holant.Complexity.TM2FramedListSelectErase
