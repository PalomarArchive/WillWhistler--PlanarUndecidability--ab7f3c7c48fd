module

public import Undec.Core.Holant.Complexity.TM2.ProductSwap.Definition

/-!
# Exact run of opaque product exchange

The parser stores both opaque component words in reverse. It emits the old
first component as the new suffix and then frames the old second component
as the new first field. The complete run is exact on every canonical product
encoding.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2ProductSwap

open Turing
open Undec.Core.Holant.Complexity.TM2Run

@[simp]
theorem swapStacks_update_input
    (input replacement first second output : List Bool) :
    Function.update
        (swapStacks input first second output)
        .input replacement =
      swapStacks replacement first second output := by
  funext stack
  cases stack <;> simp [swapStacks]

@[simp]
theorem swapStacks_update_firstReverse
    (input first replacement second output : List Bool) :
    Function.update
        (swapStacks input first second output)
        .firstReverse replacement =
      swapStacks input replacement second output := by
  funext stack
  cases stack <;> simp [swapStacks]

@[simp]
theorem swapStacks_update_secondReverse
    (input first second replacement output : List Bool) :
    Function.update
        (swapStacks input first second output)
        .secondReverse replacement =
      swapStacks input first replacement output := by
  funext stack
  cases stack <;> simp [swapStacks]

@[simp]
theorem swapStacks_update_output
    (input first second output replacement : List Bool) :
    Function.update
        (swapStacks input first second output)
        .output replacement =
      swapStacks input first second replacement := by
  funext stack
  cases stack <;> simp [swapStacks]

theorem initList_eq_swapCfg
    (word : List Bool) :
    Turing.initList machine word =
      swapCfg .firstToken none word [] [] [] := by
  unfold Turing.initList swapCfg swapStacks machine
  congr 1
  funext stack
  cases stack <;> rfl

theorem step_firstToken_payload
    (state : State)
    (bit : Bool)
    (remaining first second output : List Bool) :
    machine.step
        (swapCfg .firstToken state
          (false :: bit :: remaining)
          first second output) =
      some
        (swapCfg .firstPayload (some false)
          (bit :: remaining) first second output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, swapCfg]
  rfl

theorem step_firstPayload
    (state : State)
    (bit : Bool)
    (remaining first second output : List Bool) :
    machine.step
        (swapCfg .firstPayload state
          (bit :: remaining) first second output) =
      some
        (swapCfg .firstToken (some bit)
          remaining (bit :: first) second output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, swapCfg]
  rfl

theorem step_firstToken_delimiter
    (state : State)
    (remaining first second output : List Bool) :
    machine.step
        (swapCfg .firstToken state
          (true :: remaining) first second output) =
      some
        (swapCfg .scanSecond (some true)
          remaining first second output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, swapCfg]
  rfl

theorem step_scanSecond_cons
    (state : State)
    (bit : Bool)
    (remaining first second output : List Bool) :
    machine.step
        (swapCfg .scanSecond state
          (bit :: remaining) first second output) =
      some
        (swapCfg .scanSecond (some bit)
          remaining first (bit :: second) output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, swapCfg]
  rfl

theorem step_scanSecond_nil
    (state : State)
    (first second output : List Bool) :
    machine.step
        (swapCfg .scanSecond state
          [] first second output) =
      some
        (swapCfg .emitFirst none
          [] first second output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, swapCfg]
  rfl

theorem step_emitFirst_cons
    (state : State)
    (bit : Bool)
    (remaining second output : List Bool) :
    machine.step
        (swapCfg .emitFirst state
          [] (bit :: remaining) second output) =
      some
        (swapCfg .emitFirst (some bit)
          [] remaining second (bit :: output)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, swapCfg]
  rfl

theorem step_emitFirst_nil
    (state : State)
    (second output : List Bool) :
    machine.step
        (swapCfg .emitFirst state
          [] [] second output) =
      some
        (swapCfg .delimiter none
          [] [] second output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, swapCfg]
  rfl

theorem step_delimiter
    (state : State)
    (second output : List Bool) :
    machine.step
        (swapCfg .delimiter state
          [] [] second output) =
      some
        (swapCfg .emitSecond state
          [] [] second (true :: output)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, swapCfg]
  rfl

theorem step_emitSecond_cons
    (state : State)
    (bit : Bool)
    (remaining output : List Bool) :
    machine.step
        (swapCfg .emitSecond state
          [] [] (bit :: remaining) output) =
      some
        (swapCfg .emitSecond (some bit)
          [] [] remaining
          (false :: bit :: output)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, swapCfg]
  rfl

theorem step_emitSecond_nil
    (state : State)
    (output : List Bool) :
    machine.step
        (swapCfg .emitSecond state
          [] [] [] output) =
      some
        (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    Turing.haltList, machine, swapCfg, swapStacks]
  congr 2
  funext stack
  cases stack <;> rfl

/-- Parse the first-component frame and retain its payload in reverse. -/
def scanFirst_evalsInTime
    (state : State)
    (first remaining stored second output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (swapCfg .firstToken state
        (productFirstFrame first ++ remaining)
        stored second output)
      (some
        (swapCfg .scanSecond (some true)
          remaining (first.reverse ++ stored)
          second output))
      (2 * first.length + 1) := by
  induction first generalizing state stored with
  | nil =>
      simpa [productFirstFrame] using
        (evalsToInTime_one machine.step
          (step_firstToken_delimiter
            state remaining stored second output))
  | cons bit first induction =>
      have token :=
        evalsToInTime_one machine.step
          (step_firstToken_payload state bit
            (productFirstFrame first ++ remaining)
            stored second output)
      have payload :=
        evalsToInTime_one machine.step
          (step_firstPayload (some false) bit
            (productFirstFrame first ++ remaining)
            stored second output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (swapCfg .firstToken state
            (productFirstFrame (bit :: first) ++ remaining)
            stored second output)
          (swapCfg .firstPayload (some false)
            (bit :: productFirstFrame first ++ remaining)
            stored second output)
          (some
            (swapCfg .firstToken (some bit)
              (productFirstFrame first ++ remaining)
              (bit :: stored) second output))
          (by
            simpa [productFirstFrame,
              List.append_assoc] using token)
          payload
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 2 (2 * first.length + 1)
          (swapCfg .firstToken state
            (productFirstFrame (bit :: first) ++ remaining)
            stored second output)
          (swapCfg .firstToken (some bit)
            (productFirstFrame first ++ remaining)
            (bit :: stored) second output)
          (some
            (swapCfg .scanSecond (some true)
              remaining
              (first.reverse ++ bit :: stored)
              second output))
          (by simpa using firstTwo)
          (induction (some bit) (bit :: stored))
      convert complete using 1 <;>
        simp [List.reverse_cons,
          List.append_assoc] <;>
        omega

/-- Reverse the unframed second component onto private storage. -/
def scanSecond_evalsInTime
    (state : State)
    (remaining first second output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (swapCfg .scanSecond state
        remaining first second output)
      (some
        (swapCfg .emitFirst none
          [] first
          (remaining.reverse ++ second)
          output))
      (remaining.length + 1) := by
  induction remaining generalizing state second with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_scanSecond_nil state first second output))
  | cons bit remaining induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_scanSecond_cons state bit remaining
            first second output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (remaining.length + 1)
          (swapCfg .scanSecond state
            (bit :: remaining) first second output)
          (swapCfg .scanSecond (some bit)
            remaining first (bit :: second) output)
          (some
            (swapCfg .emitFirst none
              [] first
              (remaining.reverse ++ bit :: second)
              output))
          firstStep
          (induction (some bit) (bit :: second))
      convert complete using 1 <;>
        simp [List.reverse_cons,
          List.append_assoc]

/-- Emit the old first component as the new unframed suffix. -/
def emitFirst_evalsInTime
    (state : State)
    (remaining second output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (swapCfg .emitFirst state
        [] remaining second output)
      (some
        (swapCfg .delimiter none
          [] [] second
          (remaining.reverse ++ output)))
      (remaining.length + 1) := by
  induction remaining generalizing state output with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_emitFirst_nil state second output))
  | cons bit remaining induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_emitFirst_cons state bit
            remaining second output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (remaining.length + 1)
          (swapCfg .emitFirst state
            [] (bit :: remaining) second output)
          (swapCfg .emitFirst (some bit)
            [] remaining second (bit :: output))
          (some
            (swapCfg .delimiter none
              [] [] second
              (remaining.reverse ++ bit :: output)))
          firstStep
          (induction (some bit) (bit :: output))
      convert complete using 1 <;>
        simp [List.reverse_cons,
          List.append_assoc]

/-- Emit first-component payload tokens for the old second component. -/
def emitSecond_evalsInTime
    (state : State)
    (remaining output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (swapCfg .emitSecond state
        [] [] remaining output)
      (some
        (Turing.haltList machine
          (productFirstPayload remaining.reverse ++
            output)))
      (remaining.length + 1) := by
  induction remaining generalizing state output with
  | nil =>
      simpa [productFirstPayload] using
        (evalsToInTime_one machine.step
          (step_emitSecond_nil state output))
  | cons bit remaining induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_emitSecond_cons state bit
            remaining output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (remaining.length + 1)
          (swapCfg .emitSecond state
            [] [] (bit :: remaining) output)
          (swapCfg .emitSecond (some bit)
            [] [] remaining
            (false :: bit :: output))
          (some
            (Turing.haltList machine
              (productFirstPayload remaining.reverse ++
                false :: bit :: output)))
          firstStep
          (induction (some bit)
            (false :: bit :: output))
      convert complete using 1 <;>
        simp [List.reverse_cons,
          productFirstPayload_append,
          productFirstPayload,
          List.append_assoc]

/-- Complete exact run exchanging two opaque product components. -/
def swap_evalsInTime
    (first second : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (Turing.initList machine
        (productFirstFrame first ++ second))
      (some
        (Turing.haltList machine
          (productFirstFrame second ++ first)))
      (3 * first.length + 2 * second.length + 5) := by
  rw [initList_eq_swapCfg]
  have firstScan :=
    scanFirst_evalsInTime none first second [] [] []
  have secondScan :=
    scanSecond_evalsInTime (some true)
      second first.reverse [] []
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (2 * first.length + 1)
      (second.length + 1)
      (swapCfg .firstToken none
        (productFirstFrame first ++ second) [] [] [])
      (swapCfg .scanSecond (some true)
        second first.reverse [] [])
      (some
        (swapCfg .emitFirst none
          [] first.reverse second.reverse []))
      (by simpa using firstScan)
      (by simpa using secondScan)
  have firstEmit :=
    emitFirst_evalsInTime none
      first.reverse second.reverse []
  have firstThree :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (2 * first.length + 1 +
        (second.length + 1))
      (first.reverse.length + 1)
      (swapCfg .firstToken none
        (productFirstFrame first ++ second) [] [] [])
      (swapCfg .emitFirst none
        [] first.reverse second.reverse [])
      (some
        (swapCfg .delimiter none
          [] [] second.reverse first))
      (by
        simpa [Nat.add_comm] using firstTwo)
      (by simpa using firstEmit)
  have delimiter :=
    evalsToInTime_one machine.step
      (step_delimiter none second.reverse first)
  have firstFour :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (2 * first.length + 1 +
        (second.length + 1) +
        (first.reverse.length + 1))
      1
      (swapCfg .firstToken none
        (productFirstFrame first ++ second) [] [] [])
      (swapCfg .delimiter none
        [] [] second.reverse first)
      (some
        (swapCfg .emitSecond none
          [] [] second.reverse (true :: first)))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstThree)
      delimiter
  have secondEmit :=
    emitSecond_evalsInTime none
      second.reverse (true :: first)
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (2 * first.length + 1 +
        (second.length + 1) +
        (first.reverse.length + 1) + 1)
      (second.reverse.length + 1)
      (swapCfg .firstToken none
        (productFirstFrame first ++ second) [] [] [])
      (swapCfg .emitSecond none
        [] [] second.reverse (true :: first))
      (some
        (Turing.haltList machine
          (productFirstPayload second ++
            true :: first)))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstFour)
      (by simpa using secondEmit)
  convert complete using 1
  · rw [productFirstFrame_eq_payload_append]
    simp [List.append_assoc]
  · simp
    omega

end Undec.Core.Holant.Complexity.TM2ProductSwap
