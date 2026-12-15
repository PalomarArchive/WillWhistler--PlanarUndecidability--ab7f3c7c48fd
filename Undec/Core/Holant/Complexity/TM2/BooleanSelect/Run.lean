module

public import Undec.Core.Holant.Complexity.TM2.BooleanSelect.Definition

/-!
# Exact runs of opaque Boolean selection

Every local transition, recursive scan, and complete canonical-input run is
exposed. The proofs depend only on physical words and the public product
framing.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BooleanSelect

open Turing
open Undec.Core.Holant.Complexity.TM2Run

@[simp]
theorem selectStacks_update_input
    (input replacement reverse output : List Bool) :
    Function.update
        (selectStacks input reverse output)
        .input replacement =
      selectStacks replacement reverse output := by
  funext stack
  cases stack <;> simp [selectStacks]

@[simp]
theorem selectStacks_update_reverse
    (input reverse replacement output : List Bool) :
    Function.update
        (selectStacks input reverse output)
        .reverse replacement =
      selectStacks input replacement output := by
  funext stack
  cases stack <;> simp [selectStacks]

@[simp]
theorem selectStacks_update_output
    (input reverse output replacement : List Bool) :
    Function.update
        (selectStacks input reverse output)
        .output replacement =
      selectStacks input reverse replacement := by
  funext stack
  cases stack <;> simp [selectStacks]

theorem initList_eq_selectCfg
    (word : List Bool) :
    Turing.initList machine word =
      selectCfg .marker none word [] [] := by
  unfold Turing.initList selectCfg selectStacks machine
  congr 1
  funext stack
  cases stack <;> rfl

theorem step_marker
    (state : State)
    (remaining reverse output : List Bool) :
    machine.step
        (selectCfg .marker state
          (false :: remaining) reverse output) =
      some
        (selectCfg .condition (some false)
          remaining reverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, selectCfg]
  rfl

theorem step_condition_false
    (state : State)
    (remaining reverse output : List Bool) :
    machine.step
        (selectCfg .condition state
          (false :: remaining) reverse output) =
      some
        (selectCfg .outerDelimiterFalse (some false)
          remaining reverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, selectCfg]
  rfl

theorem step_condition_true
    (state : State)
    (remaining reverse output : List Bool) :
    machine.step
        (selectCfg .condition state
          (true :: remaining) reverse output) =
      some
        (selectCfg .outerDelimiterTrue (some true)
          remaining reverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, selectCfg]
  rfl

theorem step_outerDelimiterTrue
    (state : State)
    (remaining reverse output : List Bool) :
    machine.step
        (selectCfg .outerDelimiterTrue state
          (true :: remaining) reverse output) =
      some
        (selectCfg .trueToken (some true)
          remaining reverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, selectCfg]
  rfl

theorem step_outerDelimiterFalse
    (state : State)
    (remaining reverse output : List Bool) :
    machine.step
        (selectCfg .outerDelimiterFalse state
          (true :: remaining) reverse output) =
      some
        (selectCfg .falseToken (some true)
          remaining reverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, selectCfg]
  rfl

theorem step_trueToken_payload
    (state : State)
    (bit : Bool)
    (remaining reverse output : List Bool) :
    machine.step
        (selectCfg .trueToken state
          (false :: bit :: remaining) reverse output) =
      some
        (selectCfg .truePayload (some false)
          (bit :: remaining) reverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, selectCfg]
  rfl

theorem step_truePayload
    (state : State)
    (bit : Bool)
    (remaining reverse output : List Bool) :
    machine.step
        (selectCfg .truePayload state
          (bit :: remaining) reverse output) =
      some
        (selectCfg .trueToken (some bit)
          remaining (bit :: reverse) output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, selectCfg]
  rfl

theorem step_trueToken_delimiter
    (state : State)
    (remaining reverse output : List Bool) :
    machine.step
        (selectCfg .trueToken state
          (true :: remaining) reverse output) =
      some
        (selectCfg .trueClearSecond (some true)
          remaining reverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, selectCfg]
  rfl

theorem step_trueClearSecond_cons
    (state : State)
    (bit : Bool)
    (remaining reverse output : List Bool) :
    machine.step
        (selectCfg .trueClearSecond state
          (bit :: remaining) reverse output) =
      some
        (selectCfg .trueClearSecond (some bit)
          remaining reverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, selectCfg]
  rfl

theorem step_trueClearSecond_nil
    (state : State)
    (reverse output : List Bool) :
    machine.step
        (selectCfg .trueClearSecond state
          [] reverse output) =
      some
        (selectCfg .emit none
          [] reverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, selectCfg]
  rfl

theorem step_falseToken_payload
    (state : State)
    (bit : Bool)
    (remaining reverse output : List Bool) :
    machine.step
        (selectCfg .falseToken state
          (false :: bit :: remaining) reverse output) =
      some
        (selectCfg .falsePayload (some false)
          (bit :: remaining) reverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, selectCfg]
  rfl

theorem step_falsePayload
    (state : State)
    (bit : Bool)
    (remaining reverse output : List Bool) :
    machine.step
        (selectCfg .falsePayload state
          (bit :: remaining) reverse output) =
      some
        (selectCfg .falseToken (some bit)
          remaining reverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, selectCfg]
  rfl

theorem step_falseToken_delimiter
    (state : State)
    (remaining reverse output : List Bool) :
    machine.step
        (selectCfg .falseToken state
          (true :: remaining) reverse output) =
      some
        (selectCfg .falseReverseSecond (some true)
          remaining reverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, selectCfg]
  rfl

theorem step_falseReverseSecond_cons
    (state : State)
    (bit : Bool)
    (remaining reverse output : List Bool) :
    machine.step
        (selectCfg .falseReverseSecond state
          (bit :: remaining) reverse output) =
      some
        (selectCfg .falseReverseSecond (some bit)
          remaining (bit :: reverse) output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, selectCfg]
  rfl

theorem step_falseReverseSecond_nil
    (state : State)
    (reverse output : List Bool) :
    machine.step
        (selectCfg .falseReverseSecond state
          [] reverse output) =
      some
        (selectCfg .emit none
          [] reverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, selectCfg]
  rfl

theorem step_emit_cons
    (state : State)
    (bit : Bool)
    (remaining output : List Bool) :
    machine.step
        (selectCfg .emit state
          [] (bit :: remaining) output) =
      some
        (selectCfg .emit (some bit)
          [] remaining (bit :: output)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, selectCfg]
  rfl

theorem step_emit_nil
    (state : State)
    (output : List Bool) :
    machine.step
        (selectCfg .emit state
          [] [] output) =
      some
        (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    Turing.haltList, machine, selectCfg,
    selectStacks]
  congr 2
  funext stack
  cases stack <;> rfl

/-! ## Fixed outer Boolean prefix -/

def startTrue_evalsInTime
    (remaining : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (selectCfg .marker none
        (productFirstFrame [true] ++ remaining) [] [])
      (some
        (selectCfg .trueToken (some true)
          remaining [] []))
      3 := by
  have marker :=
    evalsToInTime_one machine.step
      (step_marker none
        (true :: true :: remaining) [] [])
  have condition :=
    evalsToInTime_one machine.step
      (step_condition_true (some false)
        (true :: remaining) [] [])
  have delimiter :=
    evalsToInTime_one machine.step
      (step_outerDelimiterTrue (some true)
        remaining [] [])
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step 1 1
      (selectCfg .marker none
        (productFirstFrame [true] ++ remaining) [] [])
      (selectCfg .condition (some false)
        (true :: true :: remaining) [] [])
      (some
        (selectCfg .outerDelimiterTrue (some true)
          (true :: remaining) [] []))
      (by
        simpa [productFirstFrame,
          List.append_assoc] using marker)
      condition
  exact
    StateTransition.EvalsToInTime.trans
      machine.step 2 1
      (selectCfg .marker none
        (productFirstFrame [true] ++ remaining) [] [])
      (selectCfg .outerDelimiterTrue (some true)
        (true :: remaining) [] [])
      (some
        (selectCfg .trueToken (some true)
          remaining [] []))
      (by simpa using firstTwo)
      delimiter

def startFalse_evalsInTime
    (remaining : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (selectCfg .marker none
        (productFirstFrame [false] ++ remaining) [] [])
      (some
        (selectCfg .falseToken (some true)
          remaining [] []))
      3 := by
  have marker :=
    evalsToInTime_one machine.step
      (step_marker none
        (false :: true :: remaining) [] [])
  have condition :=
    evalsToInTime_one machine.step
      (step_condition_false (some false)
        (true :: remaining) [] [])
  have delimiter :=
    evalsToInTime_one machine.step
      (step_outerDelimiterFalse (some false)
        remaining [] [])
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step 1 1
      (selectCfg .marker none
        (productFirstFrame [false] ++ remaining) [] [])
      (selectCfg .condition (some false)
        (false :: true :: remaining) [] [])
      (some
        (selectCfg .outerDelimiterFalse (some false)
          (true :: remaining) [] []))
      (by
        simpa [productFirstFrame,
          List.append_assoc] using marker)
      condition
  exact
    StateTransition.EvalsToInTime.trans
      machine.step 2 1
      (selectCfg .marker none
        (productFirstFrame [false] ++ remaining) [] [])
      (selectCfg .outerDelimiterFalse (some false)
        (true :: remaining) [] [])
      (some
        (selectCfg .falseToken (some true)
          remaining [] []))
      (by simpa using firstTwo)
      delimiter

/-! ## Recursive route runs -/

def trueScan_evalsInTime
    (state : State)
    (first remaining reverse output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (selectCfg .trueToken state
        (productFirstFrame first ++ remaining)
        reverse output)
      (some
        (selectCfg .trueClearSecond (some true)
          remaining (first.reverse ++ reverse) output))
      (2 * first.length + 1) := by
  induction first generalizing state reverse with
  | nil =>
      simpa [productFirstFrame] using
        (evalsToInTime_one machine.step
          (step_trueToken_delimiter
            state remaining reverse output))
  | cons bit first induction =>
      have token :=
        evalsToInTime_one machine.step
          (step_trueToken_payload state bit
            (productFirstFrame first ++ remaining)
            reverse output)
      have payload :=
        evalsToInTime_one machine.step
          (step_truePayload (some false) bit
            (productFirstFrame first ++ remaining)
            reverse output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (selectCfg .trueToken state
            (productFirstFrame (bit :: first) ++ remaining)
            reverse output)
          (selectCfg .truePayload (some false)
            (bit :: productFirstFrame first ++ remaining)
            reverse output)
          (some
            (selectCfg .trueToken (some bit)
              (productFirstFrame first ++ remaining)
              (bit :: reverse) output))
          (by
            simpa [productFirstFrame,
              List.append_assoc] using token)
          payload
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 2
          (2 * first.length + 1)
          (selectCfg .trueToken state
            (productFirstFrame (bit :: first) ++ remaining)
            reverse output)
          (selectCfg .trueToken (some bit)
            (productFirstFrame first ++ remaining)
            (bit :: reverse) output)
          (some
            (selectCfg .trueClearSecond (some true)
              remaining
              (first.reverse ++ bit :: reverse)
              output))
          (by simpa using firstTwo)
          (induction (some bit) (bit :: reverse))
      convert complete using 1 <;>
        simp [List.reverse_cons,
          List.append_assoc, Nat.mul_add]

def falseScan_evalsInTime
    (state : State)
    (first remaining reverse output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (selectCfg .falseToken state
        (productFirstFrame first ++ remaining)
        reverse output)
      (some
        (selectCfg .falseReverseSecond (some true)
          remaining reverse output))
      (2 * first.length + 1) := by
  induction first generalizing state with
  | nil =>
      simpa [productFirstFrame] using
        (evalsToInTime_one machine.step
          (step_falseToken_delimiter
            state remaining reverse output))
  | cons bit first induction =>
      have token :=
        evalsToInTime_one machine.step
          (step_falseToken_payload state bit
            (productFirstFrame first ++ remaining)
            reverse output)
      have payload :=
        evalsToInTime_one machine.step
          (step_falsePayload (some false) bit
            (productFirstFrame first ++ remaining)
            reverse output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (selectCfg .falseToken state
            (productFirstFrame (bit :: first) ++ remaining)
            reverse output)
          (selectCfg .falsePayload (some false)
            (bit :: productFirstFrame first ++ remaining)
            reverse output)
          (some
            (selectCfg .falseToken (some bit)
              (productFirstFrame first ++ remaining)
              reverse output))
          (by
            simpa [productFirstFrame,
              List.append_assoc] using token)
          payload
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 2
          (2 * first.length + 1)
          (selectCfg .falseToken state
            (productFirstFrame (bit :: first) ++ remaining)
            reverse output)
          (selectCfg .falseToken (some bit)
            (productFirstFrame first ++ remaining)
            reverse output)
          (some
            (selectCfg .falseReverseSecond (some true)
              remaining reverse output))
          (by simpa using firstTwo)
          (induction (some bit))
      simpa [Nat.mul_add] using complete

def trueClearSecond_evalsInTime
    (state : State)
    (remaining reverse output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (selectCfg .trueClearSecond state
        remaining reverse output)
      (some
        (selectCfg .emit none
          [] reverse output))
      (remaining.length + 1) := by
  induction remaining generalizing state with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_trueClearSecond_nil
            state reverse output))
  | cons bit remaining induction =>
      have first :=
        evalsToInTime_one machine.step
          (step_trueClearSecond_cons state bit
            remaining reverse output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (remaining.length + 1)
          (selectCfg .trueClearSecond state
            (bit :: remaining) reverse output)
          (selectCfg .trueClearSecond (some bit)
            remaining reverse output)
          (some
            (selectCfg .emit none
              [] reverse output))
          first (induction (some bit))
      simpa using complete

def falseReverseSecond_evalsInTime
    (state : State)
    (remaining reverse output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (selectCfg .falseReverseSecond state
        remaining reverse output)
      (some
        (selectCfg .emit none
          [] (remaining.reverse ++ reverse) output))
      (remaining.length + 1) := by
  induction remaining generalizing state reverse with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_falseReverseSecond_nil
            state reverse output))
  | cons bit remaining induction =>
      have first :=
        evalsToInTime_one machine.step
          (step_falseReverseSecond_cons state bit
            remaining reverse output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (remaining.length + 1)
          (selectCfg .falseReverseSecond state
            (bit :: remaining) reverse output)
          (selectCfg .falseReverseSecond (some bit)
            remaining (bit :: reverse) output)
          (some
            (selectCfg .emit none
              []
              (remaining.reverse ++ bit :: reverse)
              output))
          first
          (induction (some bit) (bit :: reverse))
      convert complete using 1 <;>
        simp [List.reverse_cons,
          List.append_assoc]

def emit_evalsInTime
    (state : State)
    (reverse output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (selectCfg .emit state
        [] reverse output)
      (some
        (Turing.haltList machine
          (reverse.reverse ++ output)))
      (reverse.length + 1) := by
  induction reverse generalizing state output with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_emit_nil state output))
  | cons bit reverse induction =>
      have first :=
        evalsToInTime_one machine.step
          (step_emit_cons state bit reverse output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (reverse.length + 1)
          (selectCfg .emit state
            [] (bit :: reverse) output)
          (selectCfg .emit (some bit)
            [] reverse (bit :: output))
          (some
            (Turing.haltList machine
              (reverse.reverse ++ bit :: output)))
          first (induction (some bit) (bit :: output))
      convert complete using 1 <;>
        simp [List.reverse_cons,
          List.append_assoc]

/-! ## Complete canonical runs -/

/-- Exact complete true-route run. -/
def selectTrue_evalsInTime
    (first second : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (Turing.initList machine
        (productFirstFrame [true] ++
          productFirstFrame first ++ second))
      (some
        (Turing.haltList machine first))
      (3 * first.length + second.length + 6) := by
  rw [initList_eq_selectCfg]
  let inner :=
    productFirstFrame first ++ second
  have start :=
    startTrue_evalsInTime inner
  have scan :=
    trueScan_evalsInTime
      (some true) first second [] []
  have clear :=
    trueClearSecond_evalsInTime
      (some true) second first.reverse []
  have emit :=
    emit_evalsInTime none first.reverse []
  have throughStart :=
    StateTransition.EvalsToInTime.trans
      machine.step 3 (2 * first.length + 1)
      (selectCfg .marker none
        (productFirstFrame [true] ++ inner) [] [])
      (selectCfg .trueToken (some true)
        inner [] [])
      (some
        (selectCfg .trueClearSecond (some true)
          second first.reverse []))
      start
      (by simpa [inner] using scan)
  have throughClear :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (3 + (2 * first.length + 1))
      (second.length + 1)
      (selectCfg .marker none
        (productFirstFrame [true] ++ inner) [] [])
      (selectCfg .trueClearSecond (some true)
        second first.reverse [])
      (some
        (selectCfg .emit none
          [] first.reverse []))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using throughStart)
      clear
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (3 + (2 * first.length + 1) +
        (second.length + 1))
      (first.reverse.length + 1)
      (selectCfg .marker none
        (productFirstFrame [true] ++ inner) [] [])
      (selectCfg .emit none
        [] first.reverse [])
      (some
        (Turing.haltList machine first))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using throughClear)
      (by simpa using emit)
  convert complete using 1
  · simp [inner, List.append_assoc]
  · simp only [List.length_reverse]
    omega

/-- Exact complete false-route run. -/
def selectFalse_evalsInTime
    (first second : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (Turing.initList machine
        (productFirstFrame [false] ++
          productFirstFrame first ++ second))
      (some
        (Turing.haltList machine second))
      (2 * first.length + 2 * second.length + 6) := by
  rw [initList_eq_selectCfg]
  let inner :=
    productFirstFrame first ++ second
  have start :=
    startFalse_evalsInTime inner
  have scan :=
    falseScan_evalsInTime
      (some true) first second [] []
  have reverse :=
    falseReverseSecond_evalsInTime
      (some true) second [] []
  have emit :=
    emit_evalsInTime none second.reverse []
  have throughStart :=
    StateTransition.EvalsToInTime.trans
      machine.step 3 (2 * first.length + 1)
      (selectCfg .marker none
        (productFirstFrame [false] ++ inner) [] [])
      (selectCfg .falseToken (some true)
        inner [] [])
      (some
        (selectCfg .falseReverseSecond (some true)
          second [] []))
      start
      (by simpa [inner] using scan)
  have throughReverse :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (3 + (2 * first.length + 1))
      (second.length + 1)
      (selectCfg .marker none
        (productFirstFrame [false] ++ inner) [] [])
      (selectCfg .falseReverseSecond (some true)
        second [] [])
      (some
        (selectCfg .emit none
          [] second.reverse []))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using throughStart)
      (by simpa using reverse)
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (3 + (2 * first.length + 1) +
        (second.length + 1))
      (second.reverse.length + 1)
      (selectCfg .marker none
        (productFirstFrame [false] ++ inner) [] [])
      (selectCfg .emit none
        [] second.reverse [])
      (some
        (Turing.haltList machine second))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using throughReverse)
      (by simpa using emit)
  convert complete using 1
  · simp [inner, List.append_assoc]
  · simp only [List.length_reverse]
    omega

end Undec.Core.Holant.Complexity.TM2BooleanSelect
