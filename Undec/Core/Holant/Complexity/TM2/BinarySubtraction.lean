module

public import Undec.Core.Holant.Complexity.TM2.BinaryComparison

/-!
# Truncated subtraction of little-endian binary words

This module specialises the shared binary-product machine to subtraction.
The product parser and order-restoring alignment code are the same finite
instructions used by strict comparison.  During the padded borrow scan,
difference bits are accumulated most-significant-first on a private stack.

At the end:

* an active final borrow discards the wrapped finite-width digits and emits
  zero;
* otherwise a trim phase removes only non-significant high zeros and an emit
  phase restores little-endian order.

The resulting word is therefore the canonical binary encoding of truncated
natural subtraction.  Both the ordinary and incoming-unit-borrow variants
are exposed; the latter is the arithmetic kernel of guarded boundary
reflection.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinarySubtraction

open Turing
open Undec.Core.Holant.Complexity.TM2Run
open Undec.Core.Holant.Complexity.TM2BinaryComparison

/-- Shared binary-product machine in subtraction mode. -/
abbrev machine
    (incomingBorrow : Bool) : Turing.FinTM2 :=
  machineFor (.subtract incomingBorrow)

/-- Complete five-stack invariant for subtraction mode. -/
def subtractionStacks
    (incomingBorrow : Bool)
    (input reverse aligned difference output :
      List Bool) :
    ∀ stack : Stack,
      List ((machine incomingBorrow).Γ stack)
  | .input => input
  | .reverse => reverse
  | .aligned => aligned
  | .difference => difference
  | .preserved => []
  | .output => output

@[simp]
theorem subtractionStacks_update_input
    (incomingBorrow : Bool)
    (input replacement reverse aligned difference output :
      List Bool) :
    Function.update
        (subtractionStacks incomingBorrow
          input reverse aligned difference output)
        .input replacement =
      subtractionStacks incomingBorrow
        replacement reverse aligned difference output := by
  funext stack
  cases stack <;> simp [subtractionStacks]

@[simp]
theorem subtractionStacks_update_reverse
    (incomingBorrow : Bool)
    (input reverse replacement aligned difference output :
      List Bool) :
    Function.update
        (subtractionStacks incomingBorrow
          input reverse aligned difference output)
        .reverse replacement =
      subtractionStacks incomingBorrow
        input replacement aligned difference output := by
  funext stack
  cases stack <;> simp [subtractionStacks]

@[simp]
theorem subtractionStacks_update_aligned
    (incomingBorrow : Bool)
    (input reverse aligned replacement difference output :
      List Bool) :
    Function.update
        (subtractionStacks incomingBorrow
          input reverse aligned difference output)
        .aligned replacement =
      subtractionStacks incomingBorrow
        input reverse replacement difference output := by
  funext stack
  cases stack <;> simp [subtractionStacks]

@[simp]
theorem subtractionStacks_update_difference
    (incomingBorrow : Bool)
    (input reverse aligned difference replacement output :
      List Bool) :
    Function.update
        (subtractionStacks incomingBorrow
          input reverse aligned difference output)
        .difference replacement =
      subtractionStacks incomingBorrow
        input reverse aligned replacement output := by
  funext stack
  cases stack <;> simp [subtractionStacks]

@[simp]
theorem subtractionStacks_update_output
    (incomingBorrow : Bool)
    (input reverse aligned difference output replacement :
      List Bool) :
    Function.update
        (subtractionStacks incomingBorrow
          input reverse aligned difference output)
        .output replacement =
      subtractionStacks incomingBorrow
        input reverse aligned difference replacement := by
  funext stack
  cases stack <;> simp [subtractionStacks]

/-- A subtraction configuration exposing every work stack. -/
def cfg
    (incomingBorrow : Bool)
    (label : Label)
    (state : State)
    (input reverse aligned difference output :
      List Bool) :
    (machine incomingBorrow).Cfg where
  l := some label
  var := state
  stk :=
    subtractionStacks incomingBorrow
      input reverse aligned difference output

/-- Standard initial subtraction configuration. -/
theorem initList_eq_cfg
    (incomingBorrow : Bool)
    (word : List Bool) :
    Turing.initList (machine incomingBorrow) word =
      cfg incomingBorrow .firstToken
        (columnState incomingBorrow)
        word [] [] [] [] := by
  unfold Turing.initList cfg subtractionStacks
    machine machineFor Operation.initialBorrow
  congr 1
  funext stack
  cases stack <;> rfl

/-! ## Local shared-parser transitions -/

theorem step_firstToken_payload
    (incomingBorrow : Bool)
    (state : State)
    (bit : Bool)
    (remaining reverse aligned difference output :
      List Bool) :
    (machine incomingBorrow).step
        (cfg incomingBorrow .firstToken state
          (false :: bit :: remaining)
          reverse aligned difference output) =
      some
        (cfg incomingBorrow .firstPayload
          (storeFirst state (some false))
          (bit :: remaining)
          reverse aligned difference output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, subtractionStacks,
    storeFirst]
  rfl

theorem step_firstPayload
    (incomingBorrow : Bool)
    (state : State)
    (bit : Bool)
    (remaining reverse aligned difference output :
      List Bool) :
    (machine incomingBorrow).step
        (cfg incomingBorrow .firstPayload state
          (bit :: remaining)
          reverse aligned difference output) =
      some
        (cfg incomingBorrow .firstToken
          (storeFirst state (some bit))
          remaining (bit :: reverse)
          aligned difference output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, subtractionStacks,
    storeFirst]
  rfl

theorem step_firstToken_delimiter
    (incomingBorrow : Bool)
    (state : State)
    (remaining reverse aligned difference output :
      List Bool) :
    (machine incomingBorrow).step
        (cfg incomingBorrow .firstToken state
          (true :: remaining)
          reverse aligned difference output) =
      some
        (cfg incomingBorrow .align
          (storeFirst state (some true))
          remaining reverse aligned difference output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, subtractionStacks,
    storeFirst]
  rfl

theorem step_align_cons
    (incomingBorrow : Bool)
    (state : State)
    (bit : Bool)
    (remaining input aligned difference output :
      List Bool) :
    (machine incomingBorrow).step
        (cfg incomingBorrow .align state input
          (bit :: remaining) aligned difference output) =
      some
        (cfg incomingBorrow .align
          (storeFirst state (some bit))
          input remaining (bit :: aligned)
          difference output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, subtractionStacks,
    storeFirst]
  rfl

theorem step_align_nil
    (incomingBorrow : Bool)
    (state : State)
    (input aligned difference output : List Bool) :
    (machine incomingBorrow).step
        (cfg incomingBorrow .align state input
          [] aligned difference output) =
      some
        (cfg incomingBorrow .columnFirst
          (storeFirst state none)
          input [] aligned difference output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, subtractionStacks,
    storeFirst]
  rfl

/-! ## Local subtraction-column transitions -/

theorem step_columnFirst_cons
    (incomingBorrow borrow first : Bool)
    (firsts second reverse difference output :
      List Bool) :
    (machine incomingBorrow).step
        (cfg incomingBorrow .columnFirst
          (columnState borrow)
          second reverse (first :: firsts)
          difference output) =
      some
        (cfg incomingBorrow .columnSecond
          { borrow := borrow
            first := some first
            second := none }
          second reverse firsts difference output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, subtractionStacks,
    columnState, storeFirst]
  rfl

theorem step_columnFirst_nil
    (incomingBorrow borrow : Bool)
    (second reverse difference output : List Bool) :
    (machine incomingBorrow).step
        (cfg incomingBorrow .columnFirst
          (columnState borrow)
          second reverse [] difference output) =
      some
        (cfg incomingBorrow .columnSecond
          { borrow := borrow
            first := none
            second := none }
          second reverse [] difference output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, subtractionStacks,
    columnState, storeFirst]
  rfl

theorem step_columnSecond_firstOnly
    (incomingBorrow borrow first : Bool)
    (firsts reverse difference output : List Bool) :
    (machine incomingBorrow).step
        (cfg incomingBorrow .columnSecond
          { borrow := borrow
            first := some first
            second := none }
          [] reverse firsts difference output) =
      some
        (cfg incomingBorrow .columnFirst
          (columnState
            (binaryBorrowStep borrow first false))
          [] reverse firsts
          (binaryDifferenceBit borrow first false ::
            difference)
          output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, subtractionStacks,
    storeSecond, advanceBorrow,
    columnState]
  rfl

theorem step_columnSecond_secondOnly
    (incomingBorrow borrow second : Bool)
    (seconds reverse difference output : List Bool) :
    (machine incomingBorrow).step
        (cfg incomingBorrow .columnSecond
          { borrow := borrow
            first := none
            second := none }
          (second :: seconds) reverse []
          difference output) =
      some
        (cfg incomingBorrow .columnFirst
          (columnState
            (binaryBorrowStep borrow false second))
          seconds reverse []
          (binaryDifferenceBit borrow false second ::
            difference)
          output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, subtractionStacks,
    storeSecond, advanceBorrow,
    columnState]
  rfl

theorem step_columnSecond_both
    (incomingBorrow borrow first second : Bool)
    (firsts seconds reverse difference output :
      List Bool) :
    (machine incomingBorrow).step
        (cfg incomingBorrow .columnSecond
          { borrow := borrow
            first := some first
            second := none }
          (second :: seconds) reverse firsts
          difference output) =
      some
        (cfg incomingBorrow .columnFirst
          (columnState
            (binaryBorrowStep borrow first second))
          seconds reverse firsts
          (binaryDifferenceBit borrow first second ::
            difference)
          output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, subtractionStacks,
    storeSecond, advanceBorrow,
    columnState]
  rfl

/-- Exhausted columns route to discard on underflow. -/
theorem step_columnSecond_finish_borrow
    (incomingBorrow : Bool)
    (difference output : List Bool) :
    (machine incomingBorrow).step
        (cfg incomingBorrow .columnSecond
          { borrow := true
            first := none
            second := none }
          [] [] [] difference output) =
      some
        (cfg incomingBorrow .discard
          { borrow := true
            first := none
            second := none }
          [] [] [] difference output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, subtractionStacks,
    storeSecond]
  rfl

/-- Exhausted columns route to canonical high-zero trimming when no final
borrow remains. -/
theorem step_columnSecond_finish_noBorrow
    (incomingBorrow : Bool)
    (difference output : List Bool) :
    (machine incomingBorrow).step
        (cfg incomingBorrow .columnSecond
          { borrow := false
            first := none
            second := none }
          [] [] [] difference output) =
      some
        (cfg incomingBorrow .trim
          { borrow := false
            first := none
            second := none }
          [] [] [] difference output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, subtractionStacks,
    storeSecond]
  rfl

/-! ## Local discard, trim, and emit transitions -/

theorem step_discard_cons
    (incomingBorrow : Bool)
    (state : State)
    (bit : Bool)
    (remaining output : List Bool) :
    (machine incomingBorrow).step
        (cfg incomingBorrow .discard state
          [] [] [] (bit :: remaining) output) =
      some
        (cfg incomingBorrow .discard
          (storeFirst state (some bit))
          [] [] [] remaining output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, subtractionStacks,
    storeFirst]
  rfl

theorem step_discard_nil
    (incomingBorrow : Bool)
    (state : State)
    (output : List Bool) :
    (machine incomingBorrow).step
        (cfg incomingBorrow .discard state
          [] [] [] [] output) =
      some
        (Turing.haltList
          (machine incomingBorrow) output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    Turing.haltList, machine, machineFor,
    cfg, subtractionStacks, storeFirst,
    Operation.initialBorrow]
  congr 2
  funext stack
  cases stack <;> rfl

theorem step_trim_false
    (incomingBorrow : Bool)
    (state : State)
    (remaining output : List Bool) :
    (machine incomingBorrow).step
        (cfg incomingBorrow .trim state
          [] [] [] (false :: remaining) output) =
      some
        (cfg incomingBorrow .trim
          (storeFirst state (some false))
          [] [] [] remaining output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, subtractionStacks,
    storeFirst]
  rfl

theorem step_trim_true
    (incomingBorrow : Bool)
    (state : State)
    (remaining output : List Bool) :
    (machine incomingBorrow).step
        (cfg incomingBorrow .trim state
          [] [] [] (true :: remaining) output) =
      some
        (cfg incomingBorrow .emit
          (storeFirst state (some true))
          [] [] [] remaining (true :: output)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, subtractionStacks,
    storeFirst]
  rfl

theorem step_trim_nil
    (incomingBorrow : Bool)
    (state : State)
    (output : List Bool) :
    (machine incomingBorrow).step
        (cfg incomingBorrow .trim state
          [] [] [] [] output) =
      some
        (Turing.haltList
          (machine incomingBorrow) output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    Turing.haltList, machine, machineFor,
    cfg, subtractionStacks, storeFirst,
    Operation.initialBorrow]
  congr 2
  funext stack
  cases stack <;> rfl

theorem step_emit_cons
    (incomingBorrow : Bool)
    (state : State)
    (bit : Bool)
    (remaining output : List Bool) :
    (machine incomingBorrow).step
        (cfg incomingBorrow .emit state
          [] [] [] (bit :: remaining) output) =
      some
        (cfg incomingBorrow .emit
          (storeFirst state (some bit))
          [] [] [] remaining (bit :: output)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, subtractionStacks,
    storeFirst]
  rfl

theorem step_emit_nil
    (incomingBorrow : Bool)
    (state : State)
    (output : List Bool) :
    (machine incomingBorrow).step
        (cfg incomingBorrow .emit state
          [] [] [] [] output) =
      some
        (Turing.haltList
          (machine incomingBorrow) output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    Turing.haltList, machine, machineFor,
    cfg, subtractionStacks, storeFirst,
    Operation.initialBorrow]
  congr 2
  funext stack
  cases stack <;> rfl

/-! ## Exact parsing and alignment runs -/

/-- Parse the self-delimited first word onto reversal storage. -/
def scanFirst_evalsInTime
    (incomingBorrow : Bool)
    (state : State)
    (first remaining stored aligned difference output :
      List Bool) :
    StateTransition.EvalsToInTime
      (machine incomingBorrow).step
      (cfg incomingBorrow .firstToken state
        (productFirstFrame first ++ remaining)
        stored aligned difference output)
      (some
        (cfg incomingBorrow .align
          (storeFirst state (some true))
          remaining
          (first.reverse ++ stored)
          aligned difference output))
      (2 * first.length + 1) := by
  induction first generalizing state stored with
  | nil =>
      simpa [productFirstFrame] using
        (evalsToInTime_one
          (machine incomingBorrow).step
          (step_firstToken_delimiter incomingBorrow
            state remaining stored aligned
            difference output))
  | cons bit first induction =>
      have tokenStep :
          StateTransition.EvalsToInTime
            (machine incomingBorrow).step
            (cfg incomingBorrow .firstToken state
              (productFirstFrame
                  (bit :: first) ++ remaining)
              stored aligned difference output)
            (some
              (cfg incomingBorrow .firstPayload
                (storeFirst state (some false))
                (bit ::
                  (productFirstFrame first ++
                    remaining))
                stored aligned difference output))
            1 :=
        evalsToInTime_one
          (machine incomingBorrow).step
          (by
            simpa [productFirstFrame,
                List.append_assoc] using
              (step_firstToken_payload
                incomingBorrow state bit
                (productFirstFrame first ++ remaining)
                stored aligned difference output))
      have payloadStep :
          StateTransition.EvalsToInTime
            (machine incomingBorrow).step
            (cfg incomingBorrow .firstPayload
              (storeFirst state (some false))
              (bit ::
                (productFirstFrame first ++
                  remaining))
              stored aligned difference output)
            (some
              (cfg incomingBorrow .firstToken
                (storeFirst
                  (storeFirst state (some false))
                  (some bit))
                (productFirstFrame first ++ remaining)
                (bit :: stored) aligned
                difference output))
            1 :=
        evalsToInTime_one
          (machine incomingBorrow).step
          (step_firstPayload incomingBorrow
            (storeFirst state (some false))
            bit
            (productFirstFrame first ++ remaining)
            stored aligned difference output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          (machine incomingBorrow).step 1 1
          (cfg incomingBorrow .firstToken state
            (productFirstFrame
                (bit :: first) ++ remaining)
            stored aligned difference output)
          (cfg incomingBorrow .firstPayload
            (storeFirst state (some false))
            (bit ::
              (productFirstFrame first ++
                remaining))
            stored aligned difference output)
          (some
            (cfg incomingBorrow .firstToken
              (storeFirst
                (storeFirst state (some false))
                (some bit))
              (productFirstFrame first ++ remaining)
              (bit :: stored) aligned
              difference output))
          tokenStep payloadStep
      have tailRun :=
        induction
          (storeFirst
            (storeFirst state (some false))
            (some bit))
          (bit :: stored)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine incomingBorrow).step 2
          (2 * first.length + 1)
          (cfg incomingBorrow .firstToken state
            (productFirstFrame
                (bit :: first) ++ remaining)
            stored aligned difference output)
          (cfg incomingBorrow .firstToken
            (storeFirst
              (storeFirst state (some false))
              (some bit))
            (productFirstFrame first ++ remaining)
            (bit :: stored) aligned difference output)
          (some
            (cfg incomingBorrow .align
              (storeFirst
                (storeFirst
                  (storeFirst state (some false))
                  (some bit))
                (some true))
              remaining
              (first.reverse ++ bit :: stored)
              aligned difference output))
          (by simpa using firstTwo)
          tailRun
      convert complete using 1 <;>
        simp [storeFirst, List.reverse_cons,
          List.append_assoc] <;>
        omega

/-- Restore the parsed first word's little-endian order. -/
def align_evalsInTime
    (incomingBorrow : Bool)
    (state : State)
    (input stored aligned difference output :
      List Bool) :
    StateTransition.EvalsToInTime
      (machine incomingBorrow).step
      (cfg incomingBorrow .align state
        input stored aligned difference output)
      (some
        (cfg incomingBorrow .columnFirst
          (storeFirst state none)
          input [] (stored.reverse ++ aligned)
          difference output))
      (stored.length + 1) := by
  induction stored generalizing state aligned with
  | nil =>
      simpa using
        (evalsToInTime_one
          (machine incomingBorrow).step
          (step_align_nil incomingBorrow
            state input aligned difference output))
  | cons bit stored induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            (machine incomingBorrow).step
            (cfg incomingBorrow .align state
              input (bit :: stored) aligned
              difference output)
            (some
              (cfg incomingBorrow .align
                (storeFirst state (some bit))
                input stored (bit :: aligned)
                difference output))
            1 :=
        evalsToInTime_one
          (machine incomingBorrow).step
          (step_align_cons incomingBorrow
            state bit stored input aligned
            difference output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine incomingBorrow).step
          1 (stored.length + 1)
          (cfg incomingBorrow .align state
            input (bit :: stored) aligned
            difference output)
          (cfg incomingBorrow .align
            (storeFirst state (some bit))
            input stored (bit :: aligned)
            difference output)
          (some
            (cfg incomingBorrow .columnFirst
              (storeFirst
                (storeFirst state (some bit)) none)
              input []
              (stored.reverse ++ bit :: aligned)
              difference output))
          firstStep
          (induction
            (storeFirst state (some bit))
            (bit :: aligned))
      convert complete using 1 <;>
        simp [storeFirst, List.reverse_cons,
          List.append_assoc]

/-- Parse and align the complete product prefix in exactly `3m+2` steps. -/
def prepare_evalsInTime
    (incomingBorrow : Bool)
    (first second difference output : List Bool) :
    StateTransition.EvalsToInTime
      (machine incomingBorrow).step
      (cfg incomingBorrow .firstToken
        (columnState incomingBorrow)
        (productFirstFrame first ++ second)
        [] [] difference output)
      (some
        (cfg incomingBorrow .columnFirst
          (columnState incomingBorrow)
          second [] first difference output))
      (3 * first.length + 2) := by
  have scan :=
    scanFirst_evalsInTime incomingBorrow
      (columnState incomingBorrow)
      first second [] [] difference output
  have align :=
    align_evalsInTime incomingBorrow
      (storeFirst
        (columnState incomingBorrow) (some true))
      second first.reverse [] difference output
  have complete :=
    StateTransition.EvalsToInTime.trans
      (machine incomingBorrow).step
      (2 * first.length + 1)
      (first.reverse.length + 1)
      (cfg incomingBorrow .firstToken
        (columnState incomingBorrow)
        (productFirstFrame first ++ second)
        [] [] difference output)
      (cfg incomingBorrow .align
        (storeFirst
          (columnState incomingBorrow) (some true))
        second first.reverse [] difference output)
      (some
        (cfg incomingBorrow .columnFirst
          (storeFirst
            (storeFirst
              (columnState incomingBorrow) (some true))
            none)
          second []
          (first.reverse.reverse ++ [])
          difference output))
      (by simpa using scan)
      align
  convert complete using 1 <;>
    simp [storeFirst, columnState] <;>
    omega

/-! ## Exact difference-building run -/

/-- Exact column-building cost, excluding the two terminal routing steps. -/
def buildTime : List Bool → List Bool → ℕ
  | [], [] => 0
  | _ :: firsts, [] =>
      2 + buildTime firsts []
  | [], _ :: seconds =>
      2 + buildTime [] seconds
  | _ :: firsts, _ :: seconds =>
      2 + buildTime firsts seconds

/-- Scan all nonterminal padded columns and accumulate the reversed raw
difference word. -/
def build_evalsInTime
    (incomingBorrow borrow : Bool)
    (first second difference output : List Bool) :
    StateTransition.EvalsToInTime
      (machine incomingBorrow).step
      (cfg incomingBorrow .columnFirst
        (columnState borrow)
        second [] first difference output)
      (some
        (cfg incomingBorrow .columnFirst
          (columnState
            (binaryBorrowOut borrow first second))
          [] [] []
          ((binaryDifferenceBits
              borrow first second).reverse ++
            difference)
          output))
      (buildTime first second) :=
  match first, second with
  | [], [] => by
      simpa [buildTime, binaryBorrowOut,
        binaryDifferenceBits_nil_nil] using
        StateTransition.EvalsToInTime.refl
          (machine incomingBorrow).step
          (cfg incomingBorrow .columnFirst
            (columnState borrow)
            [] [] [] difference output)
  | first :: firsts, [] => by
      have firstStep :
          StateTransition.EvalsToInTime
            (machine incomingBorrow).step
            (cfg incomingBorrow .columnFirst
              (columnState borrow)
              [] [] (first :: firsts)
              difference output)
            (some
              (cfg incomingBorrow .columnSecond
                { borrow := borrow
                  first := some first
                  second := none }
                [] [] firsts difference output))
            1 :=
        evalsToInTime_one
          (machine incomingBorrow).step
          (step_columnFirst_cons incomingBorrow
            borrow first firsts [] []
            difference output)
      have secondStep :
          StateTransition.EvalsToInTime
            (machine incomingBorrow).step
            (cfg incomingBorrow .columnSecond
              { borrow := borrow
                first := some first
                second := none }
              [] [] firsts difference output)
            (some
              (cfg incomingBorrow .columnFirst
                (columnState
                  (binaryBorrowStep borrow first false))
                [] [] firsts
                (binaryDifferenceBit borrow first false ::
                  difference)
                output))
            1 :=
        evalsToInTime_one
          (machine incomingBorrow).step
          (step_columnSecond_firstOnly
            incomingBorrow borrow first firsts []
            difference output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          (machine incomingBorrow).step 1 1
          (cfg incomingBorrow .columnFirst
            (columnState borrow)
            [] [] (first :: firsts)
            difference output)
          (cfg incomingBorrow .columnSecond
            { borrow := borrow
              first := some first
              second := none }
            [] [] firsts difference output)
          (some
            (cfg incomingBorrow .columnFirst
              (columnState
                (binaryBorrowStep borrow first false))
              [] [] firsts
              (binaryDifferenceBit borrow first false ::
                difference)
              output))
          firstStep secondStep
      have tailRun :=
        build_evalsInTime incomingBorrow
          (binaryBorrowStep borrow first false)
          firsts []
          (binaryDifferenceBit borrow first false ::
            difference)
          output
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine incomingBorrow).step
          2 (buildTime firsts [])
          (cfg incomingBorrow .columnFirst
            (columnState borrow)
            [] [] (first :: firsts)
            difference output)
          (cfg incomingBorrow .columnFirst
            (columnState
              (binaryBorrowStep borrow first false))
            [] [] firsts
            (binaryDifferenceBit borrow first false ::
              difference)
            output)
          (some
            (cfg incomingBorrow .columnFirst
              (columnState
                (binaryBorrowOut
                  (binaryBorrowStep borrow first false)
                  firsts []))
              [] [] []
              ((binaryDifferenceBits
                    (binaryBorrowStep borrow first false)
                    firsts []).reverse ++
                binaryDifferenceBit borrow first false ::
                  difference)
              output))
          (by simpa using firstTwo)
          tailRun
      simpa [buildTime, binaryBorrowOut,
        binaryDifferenceBits_cons_nil,
        List.reverse_cons, List.append_assoc,
        Nat.add_comm] using complete
  | [], second :: seconds => by
      have firstStep :
          StateTransition.EvalsToInTime
            (machine incomingBorrow).step
            (cfg incomingBorrow .columnFirst
              (columnState borrow)
              (second :: seconds) [] []
              difference output)
            (some
              (cfg incomingBorrow .columnSecond
                { borrow := borrow
                  first := none
                  second := none }
                (second :: seconds) [] []
                difference output))
            1 :=
        evalsToInTime_one
          (machine incomingBorrow).step
          (step_columnFirst_nil incomingBorrow
            borrow (second :: seconds) []
            difference output)
      have secondStep :
          StateTransition.EvalsToInTime
            (machine incomingBorrow).step
            (cfg incomingBorrow .columnSecond
              { borrow := borrow
                first := none
                second := none }
              (second :: seconds) [] []
              difference output)
            (some
              (cfg incomingBorrow .columnFirst
                (columnState
                  (binaryBorrowStep borrow false second))
                seconds [] []
                (binaryDifferenceBit borrow false second ::
                  difference)
                output))
            1 :=
        evalsToInTime_one
          (machine incomingBorrow).step
          (step_columnSecond_secondOnly
            incomingBorrow borrow second seconds []
            difference output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          (machine incomingBorrow).step 1 1
          (cfg incomingBorrow .columnFirst
            (columnState borrow)
            (second :: seconds) [] []
            difference output)
          (cfg incomingBorrow .columnSecond
            { borrow := borrow
              first := none
              second := none }
            (second :: seconds) [] []
            difference output)
          (some
            (cfg incomingBorrow .columnFirst
              (columnState
                (binaryBorrowStep borrow false second))
              seconds [] []
              (binaryDifferenceBit borrow false second ::
                difference)
              output))
          firstStep secondStep
      have tailRun :=
        build_evalsInTime incomingBorrow
          (binaryBorrowStep borrow false second)
          [] seconds
          (binaryDifferenceBit borrow false second ::
            difference)
          output
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine incomingBorrow).step
          2 (buildTime [] seconds)
          (cfg incomingBorrow .columnFirst
            (columnState borrow)
            (second :: seconds) [] []
            difference output)
          (cfg incomingBorrow .columnFirst
            (columnState
              (binaryBorrowStep borrow false second))
            seconds [] []
            (binaryDifferenceBit borrow false second ::
              difference)
            output)
          (some
            (cfg incomingBorrow .columnFirst
              (columnState
                (binaryBorrowOut
                  (binaryBorrowStep borrow false second)
                  [] seconds))
              [] [] []
              ((binaryDifferenceBits
                    (binaryBorrowStep borrow false second)
                    [] seconds).reverse ++
                binaryDifferenceBit borrow false second ::
                  difference)
              output))
          (by simpa using firstTwo)
          tailRun
      simpa [buildTime, binaryBorrowOut,
        binaryDifferenceBits_nil_cons,
        List.reverse_cons, List.append_assoc,
        Nat.add_comm] using complete
  | first :: firsts, second :: seconds => by
      have firstStep :
          StateTransition.EvalsToInTime
            (machine incomingBorrow).step
            (cfg incomingBorrow .columnFirst
              (columnState borrow)
              (second :: seconds) []
              (first :: firsts) difference output)
            (some
              (cfg incomingBorrow .columnSecond
                { borrow := borrow
                  first := some first
                  second := none }
                (second :: seconds) []
                firsts difference output))
            1 :=
        evalsToInTime_one
          (machine incomingBorrow).step
          (step_columnFirst_cons incomingBorrow
            borrow first firsts
            (second :: seconds) []
            difference output)
      have secondStep :
          StateTransition.EvalsToInTime
            (machine incomingBorrow).step
            (cfg incomingBorrow .columnSecond
              { borrow := borrow
                first := some first
                second := none }
              (second :: seconds) []
              firsts difference output)
            (some
              (cfg incomingBorrow .columnFirst
                (columnState
                  (binaryBorrowStep borrow first second))
                seconds [] firsts
                (binaryDifferenceBit borrow first second ::
                  difference)
                output))
            1 :=
        evalsToInTime_one
          (machine incomingBorrow).step
          (step_columnSecond_both incomingBorrow
            borrow first second firsts seconds []
            difference output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          (machine incomingBorrow).step 1 1
          (cfg incomingBorrow .columnFirst
            (columnState borrow)
            (second :: seconds) []
            (first :: firsts) difference output)
          (cfg incomingBorrow .columnSecond
            { borrow := borrow
              first := some first
              second := none }
            (second :: seconds) []
            firsts difference output)
          (some
            (cfg incomingBorrow .columnFirst
              (columnState
                (binaryBorrowStep borrow first second))
              seconds [] firsts
              (binaryDifferenceBit borrow first second ::
                difference)
              output))
          firstStep secondStep
      have tailRun :=
        build_evalsInTime incomingBorrow
          (binaryBorrowStep borrow first second)
          firsts seconds
          (binaryDifferenceBit borrow first second ::
            difference)
          output
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine incomingBorrow).step
          2 (buildTime firsts seconds)
          (cfg incomingBorrow .columnFirst
            (columnState borrow)
            (second :: seconds) []
            (first :: firsts) difference output)
          (cfg incomingBorrow .columnFirst
            (columnState
              (binaryBorrowStep borrow first second))
            seconds [] firsts
            (binaryDifferenceBit borrow first second ::
              difference)
            output)
          (some
            (cfg incomingBorrow .columnFirst
              (columnState
                (binaryBorrowOut
                  (binaryBorrowStep borrow first second)
                  firsts seconds))
              [] [] []
              ((binaryDifferenceBits
                    (binaryBorrowStep borrow first second)
                    firsts seconds).reverse ++
                binaryDifferenceBit borrow first second ::
                  difference)
              output))
          (by simpa using firstTwo)
          tailRun
      simpa [buildTime, binaryBorrowOut,
        binaryDifferenceBits_cons_cons,
        List.reverse_cons, List.append_assoc,
        Nat.add_comm] using complete
termination_by
  first.length + second.length

/-! ## Exact terminal-phase runs -/

/-- Discard every wrapped digit after underflow. -/
def discard_evalsInTime
    (incomingBorrow : Bool)
    (state : State)
    (stored output : List Bool) :
    StateTransition.EvalsToInTime
      (machine incomingBorrow).step
      (cfg incomingBorrow .discard state
        [] [] [] stored output)
      (some
        (Turing.haltList
          (machine incomingBorrow) output))
      (stored.length + 1) := by
  induction stored generalizing state with
  | nil =>
      simpa using
        (evalsToInTime_one
          (machine incomingBorrow).step
          (step_discard_nil
            incomingBorrow state output))
  | cons bit stored induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            (machine incomingBorrow).step
            (cfg incomingBorrow .discard state
              [] [] [] (bit :: stored) output)
            (some
              (cfg incomingBorrow .discard
                (storeFirst state (some bit))
                [] [] [] stored output))
            1 :=
        evalsToInTime_one
          (machine incomingBorrow).step
          (step_discard_cons incomingBorrow
            state bit stored output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine incomingBorrow).step
          1 (stored.length + 1)
          (cfg incomingBorrow .discard state
            [] [] [] (bit :: stored) output)
          (cfg incomingBorrow .discard
            (storeFirst state (some bit))
            [] [] [] stored output)
          (some
            (Turing.haltList
              (machine incomingBorrow) output))
          firstStep
          (induction (storeFirst state (some bit)))
      simpa [Nat.add_comm] using complete

/-- Emit every remaining most-significant-first stored bit while restoring
little-endian output order. -/
def emit_evalsInTime
    (incomingBorrow : Bool)
    (state : State)
    (stored output : List Bool) :
    StateTransition.EvalsToInTime
      (machine incomingBorrow).step
      (cfg incomingBorrow .emit state
        [] [] [] stored output)
      (some
        (Turing.haltList
          (machine incomingBorrow)
          (stored.reverse ++ output)))
      (stored.length + 1) := by
  induction stored generalizing state output with
  | nil =>
      simpa using
        (evalsToInTime_one
          (machine incomingBorrow).step
          (step_emit_nil incomingBorrow state output))
  | cons bit stored induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            (machine incomingBorrow).step
            (cfg incomingBorrow .emit state
              [] [] [] (bit :: stored) output)
            (some
              (cfg incomingBorrow .emit
                (storeFirst state (some bit))
                [] [] [] stored (bit :: output)))
            1 :=
        evalsToInTime_one
          (machine incomingBorrow).step
          (step_emit_cons incomingBorrow
            state bit stored output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine incomingBorrow).step
          1 (stored.length + 1)
          (cfg incomingBorrow .emit state
            [] [] [] (bit :: stored) output)
          (cfg incomingBorrow .emit
            (storeFirst state (some bit))
            [] [] [] stored (bit :: output))
          (some
            (Turing.haltList
              (machine incomingBorrow)
              (stored.reverse ++ bit :: output)))
          firstStep
          (induction
            (storeFirst state (some bit))
            (bit :: output))
      convert complete using 1 <;>
        simp [List.reverse_cons,
          List.append_assoc, Nat.add_comm]

/-- Skip high zero bits, then emit the remaining canonical word. -/
def trim_evalsInTime
    (incomingBorrow : Bool)
    (state : State)
    (stored output : List Bool) :
    StateTransition.EvalsToInTime
      (machine incomingBorrow).step
      (cfg incomingBorrow .trim state
        [] [] [] stored output)
      (some
        (Turing.haltList
          (machine incomingBorrow)
          (canonicalLittleEndian stored.reverse ++
            output)))
      (stored.length + 1) := by
  induction stored generalizing state with
  | nil =>
      simpa [canonicalLittleEndian] using
        (evalsToInTime_one
          (machine incomingBorrow).step
          (step_trim_nil
            incomingBorrow state output))
  | cons bit stored induction =>
      cases bit with
      | false =>
          have firstStep :
              StateTransition.EvalsToInTime
                (machine incomingBorrow).step
                (cfg incomingBorrow .trim state
                  [] [] [] (false :: stored) output)
                (some
                  (cfg incomingBorrow .trim
                    (storeFirst state (some false))
                    [] [] [] stored output))
                1 :=
            evalsToInTime_one
              (machine incomingBorrow).step
              (step_trim_false incomingBorrow
                state stored output)
          have complete :=
            StateTransition.EvalsToInTime.trans
              (machine incomingBorrow).step
              1 (stored.length + 1)
              (cfg incomingBorrow .trim state
                [] [] [] (false :: stored) output)
              (cfg incomingBorrow .trim
                (storeFirst state (some false))
                [] [] [] stored output)
              (some
                (Turing.haltList
                  (machine incomingBorrow)
                  (canonicalLittleEndian
                      stored.reverse ++
                    output)))
              firstStep
              (induction
                (storeFirst state (some false)))
          convert complete using 1 <;>
            simp [List.reverse_cons,
              Nat.add_comm]
      | true =>
          have firstStep :
              StateTransition.EvalsToInTime
                (machine incomingBorrow).step
                (cfg incomingBorrow .trim state
                  [] [] [] (true :: stored) output)
                (some
                  (cfg incomingBorrow .emit
                    (storeFirst state (some true))
                    [] [] [] stored (true :: output)))
                1 :=
            evalsToInTime_one
              (machine incomingBorrow).step
              (step_trim_true incomingBorrow
                state stored output)
          have complete :=
            StateTransition.EvalsToInTime.trans
              (machine incomingBorrow).step
              1 (stored.length + 1)
              (cfg incomingBorrow .trim state
                [] [] [] (true :: stored) output)
              (cfg incomingBorrow .emit
                (storeFirst state (some true))
                [] [] [] stored (true :: output))
              (some
                (Turing.haltList
                  (machine incomingBorrow)
                  (stored.reverse ++ true :: output)))
              firstStep
              (emit_evalsInTime incomingBorrow
                (storeFirst state (some true))
                stored (true :: output))
          convert complete using 1 <;>
            simp [List.reverse_cons,
              List.append_assoc, Nat.add_comm]

/-! ## Finalisation and complete exact run -/

/-- Semantic terminal word selected by the final borrow. -/
def finishWord
    (finalBorrow : Bool)
    (digits : List Bool) : List Bool :=
  match finalBorrow with
  | true => []
  | false => canonicalLittleEndian digits

/-- Route an exhausted column scan through discard or trim and halt. -/
def finish_evalsInTime
    (incomingBorrow finalBorrow : Bool)
    (digits output : List Bool) :
    StateTransition.EvalsToInTime
      (machine incomingBorrow).step
      (cfg incomingBorrow .columnFirst
        (columnState finalBorrow)
        [] [] [] digits.reverse output)
      (some
        (Turing.haltList
          (machine incomingBorrow)
          (finishWord finalBorrow digits ++ output)))
      (digits.length + 3) := by
  cases finalBorrow with
  | false =>
      have firstStep :
          StateTransition.EvalsToInTime
            (machine incomingBorrow).step
            (cfg incomingBorrow .columnFirst
              (columnState false)
              [] [] [] digits.reverse output)
            (some
              (cfg incomingBorrow .columnSecond
                { borrow := false
                  first := none
                  second := none }
                [] [] [] digits.reverse output))
            1 :=
        evalsToInTime_one
          (machine incomingBorrow).step
          (step_columnFirst_nil incomingBorrow
            false [] [] digits.reverse output)
      have routeStep :
          StateTransition.EvalsToInTime
            (machine incomingBorrow).step
            (cfg incomingBorrow .columnSecond
              { borrow := false
                first := none
                second := none }
              [] [] [] digits.reverse output)
            (some
              (cfg incomingBorrow .trim
                { borrow := false
                  first := none
                  second := none }
                [] [] [] digits.reverse output))
            1 :=
        evalsToInTime_one
          (machine incomingBorrow).step
          (step_columnSecond_finish_noBorrow
            incomingBorrow digits.reverse output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          (machine incomingBorrow).step 1 1
          (cfg incomingBorrow .columnFirst
            (columnState false)
            [] [] [] digits.reverse output)
          (cfg incomingBorrow .columnSecond
            { borrow := false
              first := none
              second := none }
            [] [] [] digits.reverse output)
          (some
            (cfg incomingBorrow .trim
              { borrow := false
                first := none
                second := none }
              [] [] [] digits.reverse output))
          firstStep routeStep
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine incomingBorrow).step
          2 (digits.reverse.length + 1)
          (cfg incomingBorrow .columnFirst
            (columnState false)
            [] [] [] digits.reverse output)
          (cfg incomingBorrow .trim
            { borrow := false
              first := none
              second := none }
            [] [] [] digits.reverse output)
          (some
            (Turing.haltList
              (machine incomingBorrow)
              (canonicalLittleEndian
                  digits.reverse.reverse ++
                output)))
          (by simpa using firstTwo)
          (trim_evalsInTime incomingBorrow
            { borrow := false
              first := none
              second := none }
            digits.reverse output)
      convert complete using 1 <;>
        simp [finishWord]
  | true =>
      have firstStep :
          StateTransition.EvalsToInTime
            (machine incomingBorrow).step
            (cfg incomingBorrow .columnFirst
              (columnState true)
              [] [] [] digits.reverse output)
            (some
              (cfg incomingBorrow .columnSecond
                { borrow := true
                  first := none
                  second := none }
                [] [] [] digits.reverse output))
            1 :=
        evalsToInTime_one
          (machine incomingBorrow).step
          (step_columnFirst_nil incomingBorrow
            true [] [] digits.reverse output)
      have routeStep :
          StateTransition.EvalsToInTime
            (machine incomingBorrow).step
            (cfg incomingBorrow .columnSecond
              { borrow := true
                first := none
                second := none }
              [] [] [] digits.reverse output)
            (some
              (cfg incomingBorrow .discard
                { borrow := true
                  first := none
                  second := none }
                [] [] [] digits.reverse output))
            1 :=
        evalsToInTime_one
          (machine incomingBorrow).step
          (step_columnSecond_finish_borrow
            incomingBorrow digits.reverse output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          (machine incomingBorrow).step 1 1
          (cfg incomingBorrow .columnFirst
            (columnState true)
            [] [] [] digits.reverse output)
          (cfg incomingBorrow .columnSecond
            { borrow := true
              first := none
              second := none }
            [] [] [] digits.reverse output)
          (some
            (cfg incomingBorrow .discard
              { borrow := true
                first := none
                second := none }
              [] [] [] digits.reverse output))
          firstStep routeStep
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine incomingBorrow).step
          2 (digits.reverse.length + 1)
          (cfg incomingBorrow .columnFirst
            (columnState true)
            [] [] [] digits.reverse output)
          (cfg incomingBorrow .discard
            { borrow := true
              first := none
              second := none }
            [] [] [] digits.reverse output)
          (some
            (Turing.haltList
              (machine incomingBorrow) output))
          (by simpa using firstTwo)
          (discard_evalsInTime incomingBorrow
            { borrow := true
              first := none
              second := none }
            digits.reverse output)
      convert complete using 1 <;>
        simp [finishWord]

/-- Exact complete running time of subtraction on two raw words. -/
def subtractionTime
    (incomingBorrow : Bool)
    (first second : List Bool) : ℕ :=
  3 * first.length + 2 +
    buildTime first second +
    (binaryDifferenceBits
      incomingBorrow first second).length + 3

/-- Semantic raw-word subtraction operation. -/
def truncatedDifferenceWords
    (incomingBorrow : Bool)
    (words : List Bool × List Bool) : List Bool :=
  binaryTruncatedDifferenceBits incomingBorrow
    words.1 words.2

/-- Complete exact run under Undec.Core.Holant's self-delimiting raw-word product
encoding. -/
def truncatedDifferenceWords_evalsInTime
    (incomingBorrow : Bool)
    (first second : List Bool) :
    StateTransition.EvalsToInTime
      (machine incomingBorrow).step
      (Turing.initList (machine incomingBorrow)
        ((prodBitEncoding
            bitstringEncoding bitstringEncoding).encode
          (first, second)))
      (some
        (Turing.haltList
          (machine incomingBorrow)
          (bitstringEncoding.encode
            (truncatedDifferenceWords
              incomingBorrow (first, second)))))
      (subtractionTime
        incomingBorrow first second) := by
  rw [initList_eq_cfg]
  have preparation :=
    prepare_evalsInTime incomingBorrow
      first second [] []
  have build :=
    build_evalsInTime incomingBorrow incomingBorrow
      first second [] []
  let digits :=
    binaryDifferenceBits
      incomingBorrow first second
  let finalBorrow :=
    binaryBorrowOut incomingBorrow first second
  have finish :=
    finish_evalsInTime incomingBorrow
      finalBorrow digits []
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      (machine incomingBorrow).step
      (3 * first.length + 2)
      (buildTime first second)
      (cfg incomingBorrow .firstToken
        (columnState incomingBorrow)
        (productFirstFrame first ++ second)
        [] [] [] [])
      (cfg incomingBorrow .columnFirst
        (columnState incomingBorrow)
        second [] first [] [])
      (some
        (cfg incomingBorrow .columnFirst
          (columnState finalBorrow)
          [] [] [] (digits.reverse ++ []) []))
      preparation
      (by simpa [digits, finalBorrow] using build)
  have complete :=
    StateTransition.EvalsToInTime.trans
      (machine incomingBorrow).step
      (3 * first.length + 2 +
        buildTime first second)
      (digits.length + 3)
      (cfg incomingBorrow .firstToken
        (columnState incomingBorrow)
        (productFirstFrame first ++ second)
        [] [] [] [])
      (cfg incomingBorrow .columnFirst
        (columnState finalBorrow)
        [] [] [] digits.reverse [])
      (some
        (Turing.haltList
          (machine incomingBorrow)
          (finishWord finalBorrow digits ++ [])))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstTwo)
      finish
  convert complete using 1 <;>
    simp [prodBitEncoding_encode,
      bitstringEncoding_encode,
      truncatedDifferenceWords,
      binaryTruncatedDifferenceBits,
      finishWord, digits, finalBorrow,
      subtractionTime, Nat.add_comm,
      Nat.add_left_comm, Nat.add_assoc] <;>
    rfl

/-! ## Linear bound and standard endpoint -/

/-- Difference construction takes exactly two transitions per emitted raw
digit. -/
theorem buildTime_eq_two_mul_length
    (borrow : Bool)
    (first second : List Bool) :
    buildTime first second =
      2 *
        (binaryDifferenceBits
          borrow first second).length := by
  induction first generalizing borrow second with
  | nil =>
      induction second generalizing borrow with
      | nil =>
          simp [buildTime]
      | cons second seconds induction =>
          have tail :=
            induction
              (binaryBorrowStep borrow false second)
          simp only [buildTime,
            binaryDifferenceBits_nil_cons,
            List.length_cons] at tail ⊢
          omega
  | cons first firsts induction =>
      cases second with
      | nil =>
          have tail :=
            induction
              (binaryBorrowStep borrow first false) []
          simp only [buildTime,
            binaryDifferenceBits_cons_nil,
            List.length_cons] at tail ⊢
          omega
      | cons second seconds =>
          have tail :=
            induction
              (binaryBorrowStep borrow first second)
              seconds
          simp only [buildTime,
            binaryDifferenceBits_cons_cons,
            List.length_cons] at tail ⊢
          omega

/-- The complete exact run fits `3X+2` in self-delimiting encoded input
length. -/
theorem subtractionTime_le
    (incomingBorrow : Bool)
    (first second : List Bool) :
    subtractionTime incomingBorrow first second ≤
      3 *
          (prodBitEncoding
              bitstringEncoding bitstringEncoding).size
            (first, second) +
        2 := by
  have build :=
    buildTime_eq_two_mul_length
      incomingBorrow first second
  have digits :=
    binaryDifferenceBits_length_le
      incomingBorrow first second
  simp only [prodBitEncoding_size,
    bitstringEncoding_size]
  unfold subtractionTime
  omega

/-- Canonical truncated subtraction output is no longer than its encoded
raw-word pair input. -/
theorem truncatedDifferenceWords_size_le
    (incomingBorrow : Bool)
    (words : List Bool × List Bool) :
    bitstringEncoding.size
        (truncatedDifferenceWords incomingBorrow words) ≤
      (prodBitEncoding
        bitstringEncoding bitstringEncoding).size words := by
  rcases words with ⟨first, second⟩
  have output :=
    binaryTruncatedDifferenceBits_length_le
      incomingBorrow first second
  simp only [truncatedDifferenceWords,
    bitstringEncoding_size,
    prodBitEncoding_size]
  omega

/-- Raw-word truncated subtraction has polynomial output size. -/
theorem truncatedDifferenceWords_polynomialOutputSize
    (incomingBorrow : Bool) :
    PolynomialOutputSize
      (prodBitEncoding
        bitstringEncoding bitstringEncoding)
      bitstringEncoding
      (truncatedDifferenceWords incomingBorrow) := by
  refine ⟨1, 1, ?_⟩
  intro words
  have bound :=
    truncatedDifferenceWords_size_le
      incomingBorrow words
  simpa using bound.trans
    (Nat.le_add_right
      ((prodBitEncoding
        bitstringEncoding bitstringEncoding).size
          words)
      1)

/-- Explicit standard-machine witness for raw-word truncated subtraction
with a fixed incoming borrow. -/
noncomputable def truncatedDifferenceWordsPolytimeWitness
    (incomingBorrow : Bool) :
    Turing.TM2ComputableInPolyTime
      (prodBitEncoding
        bitstringEncoding bitstringEncoding).encode
      bitstringEncoding.encode
      (truncatedDifferenceWords incomingBorrow) where
  tm := machine incomingBorrow
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 3 * Polynomial.X + 2
  outputsFun words := by
    rcases words with ⟨first, second⟩
    unfold Turing.TM2OutputsInTime
    have run :=
      EvalsToInTime.mono
        (secondBound :=
          Polynomial.eval
            ((prodBitEncoding
                bitstringEncoding
                bitstringEncoding).encode
              (first, second)).length
            (3 * Polynomial.X + 2))
        (truncatedDifferenceWords_evalsInTime
          incomingBorrow first second)
        (by
          simp only [Polynomial.eval_add,
            Polynomial.eval_mul,
            Polynomial.eval_ofNat,
            Polynomial.eval_X]
          simpa [BitEncoding.size] using
            subtractionTime_le
              incomingBorrow first second)
    convert run using 1 <;> simp

/-- Raw-word truncated subtraction reaches Undec.Core.Holant's standard
polynomial-time endpoint. -/
theorem truncatedDifferenceWords_polytime
    (incomingBorrow : Bool) :
    PolytimeComputable
      (prodBitEncoding
        bitstringEncoding bitstringEncoding)
      bitstringEncoding
      (truncatedDifferenceWords incomingBorrow) :=
  ⟨truncatedDifferenceWordsPolytimeWitness
    incomingBorrow⟩

end Undec.Core.Holant.Complexity.TM2BinarySubtraction
