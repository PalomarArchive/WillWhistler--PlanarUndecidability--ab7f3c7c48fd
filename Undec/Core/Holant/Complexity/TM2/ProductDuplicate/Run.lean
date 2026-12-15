module

public import Undec.Core.Holant.Complexity.TM2.ProductDuplicate.Definition

/-!
# Exact run of opaque product duplication

Every local transition and recursive phase of the duplication machine is
proved explicitly. On an input word `w`, the complete run returns exactly

```text
productFirstFrame w ++ w
```

in `3|w| + 4` transitions.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2ProductDuplicate

open Turing
open Undec.Core.Holant.Complexity.TM2Run

@[simp]
theorem duplicateStacks_update_input
    (input replacement first second output : List Bool) :
    Function.update
        (duplicateStacks input first second output)
        .input replacement =
      duplicateStacks replacement first second output := by
  funext stack
  cases stack <;> simp [duplicateStacks]

@[simp]
theorem duplicateStacks_update_firstReverse
    (input first replacement second output : List Bool) :
    Function.update
        (duplicateStacks input first second output)
        .firstReverse replacement =
      duplicateStacks input replacement second output := by
  funext stack
  cases stack <;> simp [duplicateStacks]

@[simp]
theorem duplicateStacks_update_secondReverse
    (input first second replacement output : List Bool) :
    Function.update
        (duplicateStacks input first second output)
        .secondReverse replacement =
      duplicateStacks input first replacement output := by
  funext stack
  cases stack <;> simp [duplicateStacks]

@[simp]
theorem duplicateStacks_update_output
    (input first second output replacement : List Bool) :
    Function.update
        (duplicateStacks input first second output)
        .output replacement =
      duplicateStacks input first second replacement := by
  funext stack
  cases stack <;> simp [duplicateStacks]

/-- Standard initial configurations are scanning configurations with empty
private and output stacks. -/
theorem initList_eq_duplicateCfg
    (word : List Bool) :
    Turing.initList machine word =
      duplicateCfg .scan none word [] [] [] := by
  unfold Turing.initList duplicateCfg
    duplicateStacks machine
  congr 1
  funext stack
  cases stack <;> rfl

theorem step_scan_cons
    (state : State)
    (bit : Bool)
    (remaining first second output : List Bool) :
    machine.step
        (duplicateCfg .scan state
          (bit :: remaining) first second output) =
      some
        (duplicateCfg .scan (some bit)
          remaining (bit :: first) (bit :: second)
          output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, duplicateCfg]
  rfl

theorem step_scan_nil
    (state : State)
    (first second output : List Bool) :
    machine.step
        (duplicateCfg .scan state
          [] first second output) =
      some
        (duplicateCfg .emitSecond none
          [] first second output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, duplicateCfg]
  rfl

theorem step_emitSecond_cons
    (state : State)
    (bit : Bool)
    (remaining first output : List Bool) :
    machine.step
        (duplicateCfg .emitSecond state
          [] first (bit :: remaining) output) =
      some
        (duplicateCfg .emitSecond (some bit)
          [] first remaining (bit :: output)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, duplicateCfg]
  rfl

theorem step_emitSecond_nil
    (state : State)
    (first output : List Bool) :
    machine.step
        (duplicateCfg .emitSecond state
          [] first [] output) =
      some
        (duplicateCfg .delimiter none
          [] first [] output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, duplicateCfg]
  rfl

theorem step_delimiter
    (state : State)
    (first output : List Bool) :
    machine.step
        (duplicateCfg .delimiter state
          [] first [] output) =
      some
        (duplicateCfg .emitFirst state
          [] first [] (true :: output)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, duplicateCfg]
  rfl

theorem step_emitFirst_cons
    (state : State)
    (bit : Bool)
    (remaining output : List Bool) :
    machine.step
        (duplicateCfg .emitFirst state
          [] (bit :: remaining) [] output) =
      some
        (duplicateCfg .emitFirst (some bit)
          [] remaining []
          (false :: bit :: output)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, duplicateCfg]
  rfl

theorem step_emitFirst_nil
    (state : State)
    (output : List Bool) :
    machine.step
        (duplicateCfg .emitFirst state
          [] [] [] output) =
      some
        (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    Turing.haltList, machine, duplicateCfg,
    duplicateStacks]
  congr 2
  funext stack
  cases stack <;> rfl

/-- Scan a source word into two independent reversed private copies. -/
def scan_evalsInTime
    (state : State)
    (remaining first second output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (duplicateCfg .scan state
        remaining first second output)
      (some
        (duplicateCfg .emitSecond none
          []
          (remaining.reverse ++ first)
          (remaining.reverse ++ second)
          output))
      (remaining.length + 1) := by
  induction remaining generalizing state first second with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_scan_nil state first second output))
  | cons bit remaining induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_scan_cons state bit remaining
            first second output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (remaining.length + 1)
          (duplicateCfg .scan state
            (bit :: remaining) first second output)
          (duplicateCfg .scan (some bit)
            remaining (bit :: first)
            (bit :: second) output)
          (some
            (duplicateCfg .emitSecond none []
              (remaining.reverse ++ bit :: first)
              (remaining.reverse ++ bit :: second)
              output))
          firstStep
          (induction (some bit)
            (bit :: first) (bit :: second))
      convert complete using 1 <;>
        simp [List.reverse_cons,
          List.append_assoc]

/-- Emit the unframed second copy from reversed storage. -/
def emitSecond_evalsInTime
    (state : State)
    (remaining first output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (duplicateCfg .emitSecond state
        [] first remaining output)
      (some
        (duplicateCfg .delimiter none
          [] first []
          (remaining.reverse ++ output)))
      (remaining.length + 1) := by
  induction remaining generalizing state output with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_emitSecond_nil state first output))
  | cons bit remaining induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_emitSecond_cons state bit
            remaining first output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (remaining.length + 1)
          (duplicateCfg .emitSecond state
            [] first (bit :: remaining) output)
          (duplicateCfg .emitSecond (some bit)
            [] first remaining (bit :: output))
          (some
            (duplicateCfg .delimiter none
              [] first []
              (remaining.reverse ++ bit :: output)))
          firstStep
          (induction (some bit) (bit :: output))
      convert complete using 1 <;>
        simp [List.reverse_cons,
          List.append_assoc]

/-- Emit first-component payload tokens from a reversed private copy. -/
def emitFirst_evalsInTime
    (state : State)
    (remaining output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (duplicateCfg .emitFirst state
        [] remaining [] output)
      (some
        (Turing.haltList machine
          (productFirstPayload remaining.reverse ++
            output)))
      (remaining.length + 1) := by
  induction remaining generalizing state output with
  | nil =>
      simpa [productFirstPayload] using
        (evalsToInTime_one machine.step
          (step_emitFirst_nil state output))
  | cons bit remaining induction =>
      have firstStep :=
        evalsToInTime_one machine.step
          (step_emitFirst_cons state bit
            remaining output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (remaining.length + 1)
          (duplicateCfg .emitFirst state
            [] (bit :: remaining) [] output)
          (duplicateCfg .emitFirst (some bit)
            [] remaining []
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

/-- Complete exact duplication run on one opaque source word. -/
def duplicate_evalsInTime
    (word : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (Turing.initList machine word)
      (some
        (Turing.haltList machine
          (productFirstFrame word ++ word)))
      (3 * word.length + 4) := by
  rw [initList_eq_duplicateCfg]
  have scan :=
    scan_evalsInTime none word [] [] []
  have second :=
    emitSecond_evalsInTime none
      word.reverse word.reverse []
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (word.length + 1)
      (word.reverse.length + 1)
      (duplicateCfg .scan none word [] [] [])
      (duplicateCfg .emitSecond none
        [] word.reverse word.reverse [])
      (some
        (duplicateCfg .delimiter none
          [] word.reverse [] word))
      (by simpa using scan)
      (by simpa using second)
  have delimiter :=
    evalsToInTime_one machine.step
      (step_delimiter none word.reverse word)
  have firstThree :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (word.length + 1 + (word.reverse.length + 1))
      1
      (duplicateCfg .scan none word [] [] [])
      (duplicateCfg .delimiter none
        [] word.reverse [] word)
      (some
        (duplicateCfg .emitFirst none
          [] word.reverse [] (true :: word)))
      (by
        simpa [Nat.add_comm] using firstTwo)
      delimiter
  have first :=
    emitFirst_evalsInTime none
      word.reverse (true :: word)
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (word.length + 1 +
        (word.reverse.length + 1) + 1)
      (word.reverse.length + 1)
      (duplicateCfg .scan none word [] [] [])
      (duplicateCfg .emitFirst none
        [] word.reverse [] (true :: word))
      (some
        (Turing.haltList machine
          (productFirstPayload word ++
            true :: word)))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstThree)
      (by simpa using first)
  convert complete using 1
  · rw [productFirstFrame_eq_payload_append]
    simp [List.append_assoc]
  · simp
    omega

end Undec.Core.Holant.Complexity.TM2ProductDuplicate
