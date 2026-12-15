module

public import Undec.Core.Holant.Complexity.TM2.ProductProjection.Definition

/-!
# Exact runs of opaque product projections

Every local transition and both complete initial-to-halt runs are exposed.
The proofs depend only on physical words and the public product framing.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2ProductProjection

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-! ## First projection: local transitions -/

@[simp]
theorem firstStacks_update_input
    (input replacement stored output : List Bool) :
    Function.update
        (firstStacks input stored output)
        .input replacement =
      firstStacks replacement stored output := by
  funext stack
  cases stack <;> simp [firstStacks]

@[simp]
theorem firstStacks_update_firstReverse
    (input stored replacement output : List Bool) :
    Function.update
        (firstStacks input stored output)
        .firstReverse replacement =
      firstStacks input replacement output := by
  funext stack
  cases stack <;> simp [firstStacks]

@[simp]
theorem firstStacks_update_output
    (input stored output replacement : List Bool) :
    Function.update
        (firstStacks input stored output)
        .output replacement =
      firstStacks input stored replacement := by
  funext stack
  cases stack <;> simp [firstStacks]

theorem first_initList_eq_cfg
    (word : List Bool) :
    Turing.initList firstMachine word =
      firstCfg .token none word [] [] := by
  unfold Turing.initList firstCfg firstStacks
  congr 1
  funext stack
  cases stack <;> rfl

theorem first_step_token_payload
    (state : FirstState)
    (bit : Bool)
    (remaining stored output : List Bool) :
    firstMachine.step
        (firstCfg .token state
          (false :: bit :: remaining) stored output) =
      some
        (firstCfg .payload (some false)
          (bit :: remaining) stored output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    firstMachine, firstCfg]
  rfl

theorem first_step_payload
    (state : FirstState)
    (bit : Bool)
    (remaining stored output : List Bool) :
    firstMachine.step
        (firstCfg .payload state
          (bit :: remaining) stored output) =
      some
        (firstCfg .token (some bit)
          remaining (bit :: stored) output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    firstMachine, firstCfg]
  rfl

theorem first_step_token_delimiter
    (state : FirstState)
    (remaining stored output : List Bool) :
    firstMachine.step
        (firstCfg .token state
          (true :: remaining) stored output) =
      some
        (firstCfg .clearSecond (some true)
          remaining stored output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    firstMachine, firstCfg]
  rfl

theorem first_step_clearSecond_cons
    (state : FirstState)
    (bit : Bool)
    (remaining stored output : List Bool) :
    firstMachine.step
        (firstCfg .clearSecond state
          (bit :: remaining) stored output) =
      some
        (firstCfg .clearSecond (some bit)
          remaining stored output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    firstMachine, firstCfg]
  rfl

theorem first_step_clearSecond_nil
    (state : FirstState)
    (stored output : List Bool) :
    firstMachine.step
        (firstCfg .clearSecond state [] stored output) =
      some
        (firstCfg .emit none [] stored output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    firstMachine, firstCfg]
  rfl

theorem first_step_emit_cons
    (state : FirstState)
    (bit : Bool)
    (remaining output : List Bool) :
    firstMachine.step
        (firstCfg .emit state []
          (bit :: remaining) output) =
      some
        (firstCfg .emit (some bit) []
          remaining (bit :: output)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    firstMachine, firstCfg]
  rfl

theorem first_step_emit_nil
    (state : FirstState)
    (output : List Bool) :
    firstMachine.step
        (firstCfg .emit state [] [] output) =
      some
        (Turing.haltList firstMachine output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    Turing.haltList, firstMachine,
    firstCfg, firstStacks]
  congr 2
  funext stack
  cases stack <;> rfl

/-! ## First projection: recursive and complete runs -/

def first_scan_evalsInTime
    (state : FirstState)
    (first remaining stored output : List Bool) :
    StateTransition.EvalsToInTime
      firstMachine.step
      (firstCfg .token state
        (productFirstFrame first ++ remaining)
        stored output)
      (some
        (firstCfg .clearSecond (some true)
          remaining (first.reverse ++ stored) output))
      (2 * first.length + 1) := by
  induction first generalizing state stored with
  | nil =>
      simpa [productFirstFrame] using
        (evalsToInTime_one firstMachine.step
          (first_step_token_delimiter
            state remaining stored output))
  | cons bit first induction =>
      have token :=
        evalsToInTime_one firstMachine.step
          (first_step_token_payload state bit
            (productFirstFrame first ++ remaining)
            stored output)
      have payload :=
        evalsToInTime_one firstMachine.step
          (first_step_payload (some false) bit
            (productFirstFrame first ++ remaining)
            stored output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          firstMachine.step 1 1
          (firstCfg .token state
            (productFirstFrame (bit :: first) ++ remaining)
            stored output)
          (firstCfg .payload (some false)
            (bit :: productFirstFrame first ++ remaining)
            stored output)
          (some
            (firstCfg .token (some bit)
              (productFirstFrame first ++ remaining)
              (bit :: stored) output))
          (by
            simpa [productFirstFrame,
              List.append_assoc] using token)
          payload
      have complete :=
        StateTransition.EvalsToInTime.trans
          firstMachine.step 2
          (2 * first.length + 1)
          (firstCfg .token state
            (productFirstFrame (bit :: first) ++ remaining)
            stored output)
          (firstCfg .token (some bit)
            (productFirstFrame first ++ remaining)
            (bit :: stored) output)
          (some
            (firstCfg .clearSecond (some true)
              remaining
              (first.reverse ++ bit :: stored)
              output))
          (by simpa using firstTwo)
          (induction (some bit) (bit :: stored))
      convert complete using 1 <;>
        simp [List.reverse_cons,
          List.append_assoc, Nat.mul_add]

def first_clearSecond_evalsInTime
    (state : FirstState)
    (remaining stored output : List Bool) :
    StateTransition.EvalsToInTime
      firstMachine.step
      (firstCfg .clearSecond state
        remaining stored output)
      (some
        (firstCfg .emit none [] stored output))
      (remaining.length + 1) := by
  induction remaining generalizing state with
  | nil =>
      simpa using
        (evalsToInTime_one firstMachine.step
          (first_step_clearSecond_nil state stored output))
  | cons bit remaining induction =>
      have first :=
        evalsToInTime_one firstMachine.step
          (first_step_clearSecond_cons state bit
            remaining stored output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          firstMachine.step 1
          (remaining.length + 1)
          (firstCfg .clearSecond state
            (bit :: remaining) stored output)
          (firstCfg .clearSecond (some bit)
            remaining stored output)
          (some
            (firstCfg .emit none [] stored output))
          first (induction (some bit))
      simpa using complete

def first_emit_evalsInTime
    (state : FirstState)
    (stored output : List Bool) :
    StateTransition.EvalsToInTime
      firstMachine.step
      (firstCfg .emit state [] stored output)
      (some
        (Turing.haltList firstMachine
          (stored.reverse ++ output)))
      (stored.length + 1) := by
  induction stored generalizing state output with
  | nil =>
      simpa using
        (evalsToInTime_one firstMachine.step
          (first_step_emit_nil state output))
  | cons bit stored induction =>
      have first :=
        evalsToInTime_one firstMachine.step
          (first_step_emit_cons state bit stored output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          firstMachine.step 1
          (stored.length + 1)
          (firstCfg .emit state []
            (bit :: stored) output)
          (firstCfg .emit (some bit) []
            stored (bit :: output))
          (some
            (Turing.haltList firstMachine
              (stored.reverse ++ bit :: output)))
          first (induction (some bit) (bit :: output))
      convert complete using 1 <;>
        simp [List.reverse_cons,
          List.append_assoc]

/-- Complete exact first-projection run. -/
def projectFirst_evalsInTime
    {First Second : Type}
    (firstEncoding : BitEncoding First)
    (secondEncoding : BitEncoding Second)
    (first : First)
    (second : Second) :
    StateTransition.EvalsToInTime
      firstMachine.step
      (Turing.initList firstMachine
        ((inputEncoding firstEncoding
          secondEncoding).encode (first, second)))
      (some
        (Turing.haltList firstMachine
          (firstEncoding.encode
            (projectFirst (first, second)))))
      (3 * firstEncoding.size first +
        secondEncoding.size second + 3) := by
  rw [first_initList_eq_cfg]
  have scan :=
    first_scan_evalsInTime none
      (firstEncoding.encode first)
      (secondEncoding.encode second) [] []
  have clear :=
    first_clearSecond_evalsInTime (some true)
      (secondEncoding.encode second)
      (firstEncoding.encode first).reverse []
  have emit :=
    first_emit_evalsInTime none
      (firstEncoding.encode first).reverse []
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      firstMachine.step
      (2 * firstEncoding.size first + 1)
      (secondEncoding.size second + 1)
      (firstCfg .token none
        (productFirstFrame
            (firstEncoding.encode first) ++
          secondEncoding.encode second)
        [] [])
      (firstCfg .clearSecond (some true)
        (secondEncoding.encode second)
        (firstEncoding.encode first).reverse [])
      (some
        (firstCfg .emit none []
          (firstEncoding.encode first).reverse []))
      (by simpa [BitEncoding.size] using scan)
      (by simpa [BitEncoding.size] using clear)
  have complete :=
    StateTransition.EvalsToInTime.trans
      firstMachine.step
      ((2 * firstEncoding.size first + 1) +
        (secondEncoding.size second + 1))
      (firstEncoding.size first + 1)
      (firstCfg .token none
        (productFirstFrame
            (firstEncoding.encode first) ++
          secondEncoding.encode second)
        [] [])
      (firstCfg .emit none []
        (firstEncoding.encode first).reverse [])
      (some
        (Turing.haltList firstMachine
          (firstEncoding.encode first)))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstTwo)
      (by simpa [BitEncoding.size] using emit)
  convert complete using 1
  all_goals
    (simp [inputEncoding, prodBitEncoding_encode,
      projectFirst, BitEncoding.size] <;> omega)

/-! ## Second projection: local transitions -/

@[simp]
theorem secondStacks_update_input
    (input replacement stored output : List Bool) :
    Function.update
        (secondStacks input stored output)
        .input replacement =
      secondStacks replacement stored output := by
  funext stack
  cases stack <;> simp [secondStacks]

@[simp]
theorem secondStacks_update_reverse
    (input stored replacement output : List Bool) :
    Function.update
        (secondStacks input stored output)
        .reverse replacement =
      secondStacks input replacement output := by
  funext stack
  cases stack <;> simp [secondStacks]

@[simp]
theorem secondStacks_update_output
    (input stored output replacement : List Bool) :
    Function.update
        (secondStacks input stored output)
        .output replacement =
      secondStacks input stored replacement := by
  funext stack
  cases stack <;> simp [secondStacks]

theorem second_initList_eq_cfg
    (word : List Bool) :
    Turing.initList secondMachine word =
      secondCfg .token none word [] [] := by
  unfold Turing.initList secondCfg secondStacks
  congr 1
  funext stack
  cases stack <;> rfl

theorem second_step_token_payload
    (state : SecondState)
    (bit : Bool)
    (remaining stored output : List Bool) :
    secondMachine.step
        (secondCfg .token state
          (false :: bit :: remaining) stored output) =
      some
        (secondCfg .payload (some false)
          (bit :: remaining) stored output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    secondMachine, secondCfg]
  rfl

theorem second_step_payload
    (state : SecondState)
    (bit : Bool)
    (remaining stored output : List Bool) :
    secondMachine.step
        (secondCfg .payload state
          (bit :: remaining) stored output) =
      some
        (secondCfg .token (some bit)
          remaining stored output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    secondMachine, secondCfg]
  rfl

theorem second_step_token_delimiter
    (state : SecondState)
    (remaining stored output : List Bool) :
    secondMachine.step
        (secondCfg .token state
          (true :: remaining) stored output) =
      some
        (secondCfg .reverseSecond (some true)
          remaining stored output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    secondMachine, secondCfg]
  rfl

theorem second_step_reverseSecond_cons
    (state : SecondState)
    (bit : Bool)
    (remaining stored output : List Bool) :
    secondMachine.step
        (secondCfg .reverseSecond state
          (bit :: remaining) stored output) =
      some
        (secondCfg .reverseSecond (some bit)
          remaining (bit :: stored) output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    secondMachine, secondCfg]
  rfl

theorem second_step_reverseSecond_nil
    (state : SecondState)
    (stored output : List Bool) :
    secondMachine.step
        (secondCfg .reverseSecond state
          [] stored output) =
      some
        (secondCfg .emit none [] stored output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    secondMachine, secondCfg]
  rfl

theorem second_step_emit_cons
    (state : SecondState)
    (bit : Bool)
    (remaining output : List Bool) :
    secondMachine.step
        (secondCfg .emit state []
          (bit :: remaining) output) =
      some
        (secondCfg .emit (some bit) []
          remaining (bit :: output)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    secondMachine, secondCfg]
  rfl

theorem second_step_emit_nil
    (state : SecondState)
    (output : List Bool) :
    secondMachine.step
        (secondCfg .emit state [] [] output) =
      some
        (Turing.haltList secondMachine output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    Turing.haltList, secondMachine,
    secondCfg, secondStacks]
  congr 2
  funext stack
  cases stack <;> rfl

/-! ## Second projection: recursive and complete runs -/

def second_scan_evalsInTime
    (state : SecondState)
    (first remaining stored output : List Bool) :
    StateTransition.EvalsToInTime
      secondMachine.step
      (secondCfg .token state
        (productFirstFrame first ++ remaining)
        stored output)
      (some
        (secondCfg .reverseSecond (some true)
          remaining stored output))
      (2 * first.length + 1) := by
  induction first generalizing state with
  | nil =>
      simpa [productFirstFrame] using
        (evalsToInTime_one secondMachine.step
          (second_step_token_delimiter
            state remaining stored output))
  | cons bit first induction =>
      have token :=
        evalsToInTime_one secondMachine.step
          (second_step_token_payload state bit
            (productFirstFrame first ++ remaining)
            stored output)
      have payload :=
        evalsToInTime_one secondMachine.step
          (second_step_payload (some false) bit
            (productFirstFrame first ++ remaining)
            stored output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          secondMachine.step 1 1
          (secondCfg .token state
            (productFirstFrame (bit :: first) ++ remaining)
            stored output)
          (secondCfg .payload (some false)
            (bit :: productFirstFrame first ++ remaining)
            stored output)
          (some
            (secondCfg .token (some bit)
              (productFirstFrame first ++ remaining)
              stored output))
          (by
            simpa [productFirstFrame,
              List.append_assoc] using token)
          payload
      have complete :=
        StateTransition.EvalsToInTime.trans
          secondMachine.step 2
          (2 * first.length + 1)
          (secondCfg .token state
            (productFirstFrame (bit :: first) ++ remaining)
            stored output)
          (secondCfg .token (some bit)
            (productFirstFrame first ++ remaining)
            stored output)
          (some
            (secondCfg .reverseSecond (some true)
              remaining stored output))
          (by simpa using firstTwo)
          (induction (some bit))
      simpa [Nat.mul_add] using complete

def second_reverse_evalsInTime
    (state : SecondState)
    (remaining stored output : List Bool) :
    StateTransition.EvalsToInTime
      secondMachine.step
      (secondCfg .reverseSecond state
        remaining stored output)
      (some
        (secondCfg .emit none []
          (remaining.reverse ++ stored) output))
      (remaining.length + 1) := by
  induction remaining generalizing state stored with
  | nil =>
      simpa using
        (evalsToInTime_one secondMachine.step
          (second_step_reverseSecond_nil
            state stored output))
  | cons bit remaining induction =>
      have first :=
        evalsToInTime_one secondMachine.step
          (second_step_reverseSecond_cons state bit
            remaining stored output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          secondMachine.step 1
          (remaining.length + 1)
          (secondCfg .reverseSecond state
            (bit :: remaining) stored output)
          (secondCfg .reverseSecond (some bit)
            remaining (bit :: stored) output)
          (some
            (secondCfg .emit none []
              (remaining.reverse ++ bit :: stored)
              output))
          first
          (induction (some bit) (bit :: stored))
      convert complete using 1 <;>
        simp [List.reverse_cons,
          List.append_assoc]

def second_emit_evalsInTime
    (state : SecondState)
    (stored output : List Bool) :
    StateTransition.EvalsToInTime
      secondMachine.step
      (secondCfg .emit state [] stored output)
      (some
        (Turing.haltList secondMachine
          (stored.reverse ++ output)))
      (stored.length + 1) := by
  induction stored generalizing state output with
  | nil =>
      simpa using
        (evalsToInTime_one secondMachine.step
          (second_step_emit_nil state output))
  | cons bit stored induction =>
      have first :=
        evalsToInTime_one secondMachine.step
          (second_step_emit_cons state bit stored output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          secondMachine.step 1
          (stored.length + 1)
          (secondCfg .emit state []
            (bit :: stored) output)
          (secondCfg .emit (some bit) []
            stored (bit :: output))
          (some
            (Turing.haltList secondMachine
              (stored.reverse ++ bit :: output)))
          first (induction (some bit) (bit :: output))
      convert complete using 1 <;>
        simp [List.reverse_cons,
          List.append_assoc]

/-- Complete exact second-projection run. -/
def projectSecond_evalsInTime
    {First Second : Type}
    (firstEncoding : BitEncoding First)
    (secondEncoding : BitEncoding Second)
    (first : First)
    (second : Second) :
    StateTransition.EvalsToInTime
      secondMachine.step
      (Turing.initList secondMachine
        ((inputEncoding firstEncoding
          secondEncoding).encode (first, second)))
      (some
        (Turing.haltList secondMachine
          (secondEncoding.encode
            (projectSecond (first, second)))))
      (2 * firstEncoding.size first +
        2 * secondEncoding.size second + 3) := by
  rw [second_initList_eq_cfg]
  have scan :=
    second_scan_evalsInTime none
      (firstEncoding.encode first)
      (secondEncoding.encode second) [] []
  have reverse :=
    second_reverse_evalsInTime (some true)
      (secondEncoding.encode second) [] []
  have emit :=
    second_emit_evalsInTime none
      (secondEncoding.encode second).reverse []
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      secondMachine.step
      (2 * firstEncoding.size first + 1)
      (secondEncoding.size second + 1)
      (secondCfg .token none
        (productFirstFrame
            (firstEncoding.encode first) ++
          secondEncoding.encode second)
        [] [])
      (secondCfg .reverseSecond (some true)
        (secondEncoding.encode second) [] [])
      (some
        (secondCfg .emit none []
          (secondEncoding.encode second).reverse []))
      (by simpa [BitEncoding.size] using scan)
      (by simpa [BitEncoding.size] using reverse)
  have complete :=
    StateTransition.EvalsToInTime.trans
      secondMachine.step
      ((2 * firstEncoding.size first + 1) +
        (secondEncoding.size second + 1))
      (secondEncoding.size second + 1)
      (secondCfg .token none
        (productFirstFrame
            (firstEncoding.encode first) ++
          secondEncoding.encode second)
        [] [])
      (secondCfg .emit none []
        (secondEncoding.encode second).reverse [])
      (some
        (Turing.haltList secondMachine
          (secondEncoding.encode second)))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstTwo)
      (by simpa [BitEncoding.size] using emit)
  convert complete using 1
  all_goals
    (simp [inputEncoding, prodBitEncoding_encode,
      projectSecond, BitEncoding.size] <;> omega)

end Undec.Core.Holant.Complexity.TM2ProductProjection
