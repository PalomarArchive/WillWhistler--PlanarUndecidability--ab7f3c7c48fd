module

public import Undec.Core.Holant.Complexity.TM2.FramedListSingleton.Definition

/-!
# Exact run of opaque singleton framing

The payload is first reversed onto private storage. The machine emits the
fixed separator/finish suffix and then restores the payload while inserting
one `false` marker before every bit. The complete output is exactly the
canonical singleton-list encoding.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2FramedListSingleton

open Turing
open Undec.Core.Holant.Complexity.TM2Run

@[simp]
theorem singletonStacks_update_input
    (input replacement reverse output : List Bool) :
    Function.update
        (singletonStacks input reverse output)
        .input replacement =
      singletonStacks replacement reverse output := by
  funext stack
  cases stack <;> simp [singletonStacks]

@[simp]
theorem singletonStacks_update_reverse
    (input reverse replacement output : List Bool) :
    Function.update
        (singletonStacks input reverse output)
        .reverse replacement =
      singletonStacks input replacement output := by
  funext stack
  cases stack <;> simp [singletonStacks]

@[simp]
theorem singletonStacks_update_output
    (input reverse output replacement : List Bool) :
    Function.update
        (singletonStacks input reverse output)
        .output replacement =
      singletonStacks input reverse replacement := by
  funext stack
  cases stack <;> simp [singletonStacks]

theorem initList_eq_singletonCfg
    (word : List Bool) :
    Turing.initList machine word =
      singletonCfg .scan none word [] [] := by
  unfold Turing.initList singletonCfg
    singletonStacks machine
  congr 1
  funext stack
  cases stack <;> rfl

theorem step_scan_cons
    (state : State)
    (bit : Bool)
    (remaining reverse output : List Bool) :
    machine.step
        (singletonCfg .scan state
          (bit :: remaining) reverse output) =
      some
        (singletonCfg .scan (some bit)
          remaining (bit :: reverse) output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, singletonCfg]
  rfl

theorem step_scan_nil
    (state : State)
    (reverse output : List Bool) :
    machine.step
        (singletonCfg .scan state
          [] reverse output) =
      some
        (singletonCfg .suffix none
          [] reverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, singletonCfg]
  rfl

theorem step_suffix
    (state : State)
    (reverse output : List Bool) :
    machine.step
        (singletonCfg .suffix state
          [] reverse output) =
      some
        (singletonCfg .emit state
          [] reverse
          (true :: false :: true :: true :: output)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, singletonCfg]
  rfl

theorem step_emit_cons
    (state : State)
    (bit : Bool)
    (remaining output : List Bool) :
    machine.step
        (singletonCfg .emit state
          [] (bit :: remaining) output) =
      some
        (singletonCfg .emit (some bit)
          [] remaining
          (false :: bit :: output)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, singletonCfg]
  rfl

theorem step_emit_nil
    (state : State)
    (output : List Bool) :
    machine.step
        (singletonCfg .emit state
          [] [] output) =
      some
        (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    Turing.haltList, machine, singletonCfg,
    singletonStacks]
  congr 2
  funext stack
  cases stack <;> rfl

/-- Reverse the payload onto private storage. -/
def scan_evalsInTime
    (state : State)
    (remaining reverse output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (singletonCfg .scan state
        remaining reverse output)
      (some
        (singletonCfg .suffix none
          [] (remaining.reverse ++ reverse) output))
      (remaining.length + 1) := by
  induction remaining generalizing state reverse with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_scan_nil state reverse output))
  | cons bit remaining induction =>
      have first :=
        evalsToInTime_one machine.step
          (step_scan_cons state bit remaining
            reverse output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (remaining.length + 1)
          (singletonCfg .scan state
            (bit :: remaining) reverse output)
          (singletonCfg .scan (some bit)
            remaining (bit :: reverse) output)
          (some
            (singletonCfg .suffix none
              []
              (remaining.reverse ++ bit :: reverse)
              output))
          first
          (induction (some bit) (bit :: reverse))
      convert complete using 1 <;>
        simp [List.reverse_cons,
          List.append_assoc]

/-- Restore a reversed payload while inserting its framing markers. -/
def emit_evalsInTime
    (state : State)
    (remaining output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (singletonCfg .emit state
        [] remaining output)
      (some
        (Turing.haltList machine
          (framedListPayload remaining.reverse ++
            output)))
      (remaining.length + 1) := by
  induction remaining generalizing state output with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_emit_nil state output))
  | cons bit remaining induction =>
      have first :=
        evalsToInTime_one machine.step
          (step_emit_cons state bit remaining output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (remaining.length + 1)
          (singletonCfg .emit state
            [] (bit :: remaining) output)
          (singletonCfg .emit (some bit)
            [] remaining (false :: bit :: output))
          (some
            (Turing.haltList machine
              (framedListPayload remaining.reverse ++
                false :: bit :: output)))
          first
          (induction (some bit)
            (false :: bit :: output))
      convert complete using 1 <;>
        simp [List.reverse_cons,
          framedListPayload_append,
          List.append_assoc]

/-- Complete exact run constructing the raw singleton-list word. -/
def singleton_evalsInTime
    (word : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (Turing.initList machine word)
      (some
        (Turing.haltList machine
          (framedListElement bitstringEncoding word ++
            [true, true])))
      (2 * word.length + 3) := by
  rw [initList_eq_singletonCfg]
  have scan :=
    scan_evalsInTime none word [] []
  have suffix :=
    evalsToInTime_one machine.step
      (step_suffix none word.reverse [])
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (word.length + 1) 1
      (singletonCfg .scan none word [] [])
      (singletonCfg .suffix none [] word.reverse [])
      (some
        (singletonCfg .emit none [] word.reverse
          [true, false, true, true]))
      (by simpa using scan)
      (by simpa using suffix)
  have emit :=
    emit_evalsInTime none word.reverse
      [true, false, true, true]
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (word.length + 1 + 1)
      (word.reverse.length + 1)
      (singletonCfg .scan none word [] [])
      (singletonCfg .emit none [] word.reverse
        [true, false, true, true])
      (some
        (Turing.haltList machine
          (framedListPayload word ++
            [true, false, true, true])))
      (by
        simpa [Nat.add_comm] using firstTwo)
      (by simpa using emit)
  convert complete using 1
  · simp [framedListElement,
      List.append_assoc]
  · simp
    omega

end Undec.Core.Holant.Complexity.TM2FramedListSingleton
