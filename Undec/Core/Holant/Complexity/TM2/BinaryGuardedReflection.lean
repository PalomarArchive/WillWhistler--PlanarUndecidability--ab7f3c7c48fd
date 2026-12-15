module

public import Undec.Core.Holant.Complexity.TM2.BinarySubtraction

/-!
# Guarded reflection of little-endian binary words

This module implements the data-retaining conditional at the heart of raw
boundary reversal.  On a pair `(bound, value)`, the shared borrow machine
starts with an incoming unit borrow and computes

```text
if value < bound then bound - (value + 1) else value.
```

The second word is copied to private storage during the subtraction scan.
If the final borrow reports underflow, the wrapped difference is discarded
and the original second word is restored literally.  Otherwise the stored
copy is discarded and the canonical difference is emitted.

The machine is total on arbitrary words.  Canonical natural-number
specialisation and the operation-local boundary-index theorem are separate
clients.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryGuardedReflection

open Turing
open Undec.Core.Holant.Complexity.TM2Run
open Undec.Core.Holant.Complexity.TM2BinaryComparison

/-- Shared binary-product machine in guarded-reflection mode. -/
abbrev machine : Turing.FinTM2 :=
  machineFor .guardedReflect

/-- Complete six-stack invariant for guarded reflection. -/
def reflectionStacks
    (input reverse aligned difference preserved output :
      List Bool) :
    ∀ stack : Stack, List (machine.Γ stack)
  | .input => input
  | .reverse => reverse
  | .aligned => aligned
  | .difference => difference
  | .preserved => preserved
  | .output => output

@[simp]
theorem reflectionStacks_update_input
    (input replacement reverse aligned difference preserved output :
      List Bool) :
    Function.update
        (reflectionStacks input reverse aligned difference preserved output)
        .input replacement =
      reflectionStacks replacement reverse aligned difference preserved output := by
  funext stack
  cases stack <;> simp [reflectionStacks]

@[simp]
theorem reflectionStacks_update_reverse
    (input reverse replacement aligned difference preserved output :
      List Bool) :
    Function.update
        (reflectionStacks input reverse aligned difference preserved output)
        .reverse replacement =
      reflectionStacks input replacement aligned difference preserved output := by
  funext stack
  cases stack <;> simp [reflectionStacks]

@[simp]
theorem reflectionStacks_update_aligned
    (input reverse aligned replacement difference preserved output :
      List Bool) :
    Function.update
        (reflectionStacks input reverse aligned difference preserved output)
        .aligned replacement =
      reflectionStacks input reverse replacement difference preserved output := by
  funext stack
  cases stack <;> simp [reflectionStacks]

@[simp]
theorem reflectionStacks_update_difference
    (input reverse aligned difference replacement preserved output :
      List Bool) :
    Function.update
        (reflectionStacks input reverse aligned difference preserved output)
        .difference replacement =
      reflectionStacks input reverse aligned replacement preserved output := by
  funext stack
  cases stack <;> simp [reflectionStacks]

@[simp]
theorem reflectionStacks_update_preserved
    (input reverse aligned difference preserved replacement output :
      List Bool) :
    Function.update
        (reflectionStacks input reverse aligned difference preserved output)
        .preserved replacement =
      reflectionStacks input reverse aligned difference replacement output := by
  funext stack
  cases stack <;> simp [reflectionStacks]

@[simp]
theorem reflectionStacks_update_output
    (input reverse aligned difference preserved output replacement :
      List Bool) :
    Function.update
        (reflectionStacks input reverse aligned difference preserved output)
        .output replacement =
      reflectionStacks input reverse aligned difference preserved replacement := by
  funext stack
  cases stack <;> simp [reflectionStacks]

/-- A guarded-reflection configuration exposing every work stack. -/
def cfg
    (label : Label)
    (state : State)
    (input reverse aligned difference preserved output :
      List Bool) :
    machine.Cfg where
  l := some label
  var := state
  stk :=
    reflectionStacks input reverse aligned difference preserved output

/-- Standard initial guarded-reflection configuration. -/
theorem initList_eq_cfg
    (word : List Bool) :
    Turing.initList machine word =
      cfg .firstToken (columnState true)
        word [] [] [] [] [] := by
  unfold Turing.initList cfg reflectionStacks
    machine machineFor Operation.initialBorrow
  congr 1
  funext stack
  cases stack <;> rfl

/-! ## Local parser and alignment transitions -/

theorem step_firstToken_payload
    (state : State)
    (bit : Bool)
    (remaining reverse aligned difference preserved output :
      List Bool) :
    machine.step
        (cfg .firstToken state
          (false :: bit :: remaining)
          reverse aligned difference preserved output) =
      some
        (cfg .firstPayload
          (storeFirst state (some false))
          (bit :: remaining)
          reverse aligned difference preserved output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, reflectionStacks,
    storeFirst]
  rfl

theorem step_firstPayload
    (state : State)
    (bit : Bool)
    (remaining reverse aligned difference preserved output :
      List Bool) :
    machine.step
        (cfg .firstPayload state
          (bit :: remaining)
          reverse aligned difference preserved output) =
      some
        (cfg .firstToken
          (storeFirst state (some bit))
          remaining (bit :: reverse)
          aligned difference preserved output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, reflectionStacks,
    storeFirst]
  rfl

theorem step_firstToken_delimiter
    (state : State)
    (remaining reverse aligned difference preserved output :
      List Bool) :
    machine.step
        (cfg .firstToken state
          (true :: remaining)
          reverse aligned difference preserved output) =
      some
        (cfg .align
          (storeFirst state (some true))
          remaining reverse aligned difference preserved output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, reflectionStacks,
    storeFirst]
  rfl

theorem step_align_cons
    (state : State)
    (bit : Bool)
    (remaining input aligned difference preserved output :
      List Bool) :
    machine.step
        (cfg .align state input
          (bit :: remaining) aligned difference preserved output) =
      some
        (cfg .align
          (storeFirst state (some bit))
          input remaining (bit :: aligned)
          difference preserved output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, reflectionStacks,
    storeFirst]
  rfl

theorem step_align_nil
    (state : State)
    (input aligned difference preserved output : List Bool) :
    machine.step
        (cfg .align state input
          [] aligned difference preserved output) =
      some
        (cfg .columnFirst
          (storeFirst state none)
          input [] aligned difference preserved output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, reflectionStacks,
    storeFirst]
  rfl

/-! ## Local borrow-scan transitions -/

theorem step_columnFirst_cons
    (borrow first : Bool)
    (firsts second reverse difference preserved output :
      List Bool) :
    machine.step
        (cfg .columnFirst (columnState borrow)
          second reverse (first :: firsts)
          difference preserved output) =
      some
        (cfg .columnSecond
          { borrow := borrow
            first := some first
            second := none }
          second reverse firsts difference preserved output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, reflectionStacks,
    columnState, storeFirst]
  rfl

theorem step_columnFirst_nil
    (borrow : Bool)
    (second reverse difference preserved output : List Bool) :
    machine.step
        (cfg .columnFirst (columnState borrow)
          second reverse [] difference preserved output) =
      some
        (cfg .columnSecond
          { borrow := borrow
            first := none
            second := none }
          second reverse [] difference preserved output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, reflectionStacks,
    columnState, storeFirst]
  rfl

theorem step_columnSecond_firstOnly
    (borrow first : Bool)
    (firsts reverse difference preserved output :
      List Bool) :
    machine.step
        (cfg .columnSecond
          { borrow := borrow
            first := some first
            second := none }
          [] reverse firsts difference preserved output) =
      some
        (cfg .columnFirst
          (columnState
            (binaryBorrowStep borrow first false))
          [] reverse firsts
          (binaryDifferenceBit borrow first false :: difference)
          preserved output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, reflectionStacks,
    storeSecond, advanceBorrow, columnState]
  rfl

theorem step_columnSecond_secondOnly
    (borrow second : Bool)
    (seconds reverse difference preserved output :
      List Bool) :
    machine.step
        (cfg .columnSecond
          { borrow := borrow
            first := none
            second := none }
          (second :: seconds) reverse []
          difference preserved output) =
      some
        (cfg .columnFirst
          (columnState
            (binaryBorrowStep borrow false second))
          seconds reverse []
          (binaryDifferenceBit borrow false second :: difference)
          (second :: preserved) output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, reflectionStacks,
    storeSecond, advanceBorrow, columnState]
  rfl

theorem step_columnSecond_both
    (borrow first second : Bool)
    (firsts seconds reverse difference preserved output :
      List Bool) :
    machine.step
        (cfg .columnSecond
          { borrow := borrow
            first := some first
            second := none }
          (second :: seconds) reverse firsts
          difference preserved output) =
      some
        (cfg .columnFirst
          (columnState
            (binaryBorrowStep borrow first second))
          seconds reverse firsts
          (binaryDifferenceBit borrow first second :: difference)
          (second :: preserved) output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, reflectionStacks,
    storeSecond, advanceBorrow, columnState]
  rfl

theorem step_columnSecond_finish_borrow
    (difference preserved output : List Bool) :
    machine.step
        (cfg .columnSecond
          { borrow := true
            first := none
            second := none }
          [] [] [] difference preserved output) =
      some
        (cfg .discard
          { borrow := true
            first := none
            second := none }
          [] [] [] difference preserved output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, reflectionStacks,
    storeSecond]
  rfl

theorem step_columnSecond_finish_noBorrow
    (difference preserved output : List Bool) :
    machine.step
        (cfg .columnSecond
          { borrow := false
            first := none
            second := none }
          [] [] [] difference preserved output) =
      some
        (cfg .dropPreserved
          { borrow := false
            first := none
            second := none }
          [] [] [] difference preserved output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, reflectionStacks,
    storeSecond]
  rfl

/-! ## Local terminal-phase transitions -/

theorem step_discard_cons
    (state : State)
    (bit : Bool)
    (remaining preserved output : List Bool) :
    machine.step
        (cfg .discard state
          [] [] [] (bit :: remaining) preserved output) =
      some
        (cfg .discard
          (storeFirst state (some bit))
          [] [] [] remaining preserved output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, reflectionStacks,
    storeFirst]
  rfl

theorem step_discard_nil
    (state : State)
    (preserved output : List Bool) :
    machine.step
        (cfg .discard state
          [] [] [] [] preserved output) =
      some
        (cfg .restore
          (storeFirst state none)
          [] [] [] [] preserved output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, reflectionStacks,
    storeFirst]
  rfl

theorem step_dropPreserved_cons
    (state : State)
    (bit : Bool)
    (difference remaining output : List Bool) :
    machine.step
        (cfg .dropPreserved state
          [] [] [] difference (bit :: remaining) output) =
      some
        (cfg .dropPreserved
          (storeFirst state (some bit))
          [] [] [] difference remaining output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, reflectionStacks,
    storeFirst]
  rfl

theorem step_dropPreserved_nil
    (state : State)
    (difference output : List Bool) :
    machine.step
        (cfg .dropPreserved state
          [] [] [] difference [] output) =
      some
        (cfg .trim
          (storeFirst state none)
          [] [] [] difference [] output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, reflectionStacks,
    storeFirst]
  rfl

theorem step_trim_false
    (state : State)
    (remaining output : List Bool) :
    machine.step
        (cfg .trim state
          [] [] [] (false :: remaining) [] output) =
      some
        (cfg .trim
          (storeFirst state (some false))
          [] [] [] remaining [] output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, reflectionStacks,
    storeFirst]
  rfl

theorem step_trim_true
    (state : State)
    (remaining output : List Bool) :
    machine.step
        (cfg .trim state
          [] [] [] (true :: remaining) [] output) =
      some
        (cfg .emit
          (storeFirst state (some true))
          [] [] [] remaining [] (true :: output)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, reflectionStacks,
    storeFirst]
  rfl

theorem step_trim_nil
    (state : State)
    (output : List Bool) :
    machine.step
        (cfg .trim state
          [] [] [] [] [] output) =
      some (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    Turing.haltList, machine, machineFor,
    cfg, reflectionStacks, storeFirst,
    Operation.initialBorrow]
  congr 2
  funext stack
  cases stack <;> rfl

theorem step_emit_cons
    (state : State)
    (bit : Bool)
    (remaining output : List Bool) :
    machine.step
        (cfg .emit state
          [] [] [] (bit :: remaining) [] output) =
      some
        (cfg .emit
          (storeFirst state (some bit))
          [] [] [] remaining [] (bit :: output)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, reflectionStacks,
    storeFirst]
  rfl

theorem step_emit_nil
    (state : State)
    (output : List Bool) :
    machine.step
        (cfg .emit state
          [] [] [] [] [] output) =
      some (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    Turing.haltList, machine, machineFor,
    cfg, reflectionStacks, storeFirst,
    Operation.initialBorrow]
  congr 2
  funext stack
  cases stack <;> rfl

theorem step_restore_cons
    (state : State)
    (bit : Bool)
    (remaining output : List Bool) :
    machine.step
        (cfg .restore state
          [] [] [] [] (bit :: remaining) output) =
      some
        (cfg .restore
          (storeFirst state (some bit))
          [] [] [] [] remaining (bit :: output)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, reflectionStacks,
    storeFirst]
  rfl

theorem step_restore_nil
    (state : State)
    (output : List Bool) :
    machine.step
        (cfg .restore state
          [] [] [] [] [] output) =
      some (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    Turing.haltList, machine, machineFor,
    cfg, reflectionStacks, storeFirst,
    Operation.initialBorrow]
  congr 2
  funext stack
  cases stack <;> rfl

/-! ## Exact parsing and alignment runs -/

/-- Parse the self-delimited first word onto reversal storage. -/
def scanFirst_evalsInTime
    (state : State)
    (first remaining stored aligned difference preserved output :
      List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .firstToken state
        (productFirstFrame first ++ remaining)
        stored aligned difference preserved output)
      (some
        (cfg .align
          (storeFirst state (some true))
          remaining
          (first.reverse ++ stored)
          aligned difference preserved output))
      (2 * first.length + 1) := by
  induction first generalizing state stored with
  | nil =>
      simpa [productFirstFrame] using
        (evalsToInTime_one machine.step
          (step_firstToken_delimiter state remaining
            stored aligned difference preserved output))
  | cons bit first induction =>
      have tokenStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .firstToken state
              (productFirstFrame (bit :: first) ++ remaining)
              stored aligned difference preserved output)
            (some
              (cfg .firstPayload
                (storeFirst state (some false))
                (bit :: productFirstFrame first ++ remaining)
                stored aligned difference preserved output))
            1 :=
        evalsToInTime_one machine.step
          (by
            simpa [productFirstFrame,
                List.append_assoc] using
              (step_firstToken_payload state bit
                (productFirstFrame first ++ remaining)
                stored aligned difference preserved output))
      have payloadStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .firstPayload
              (storeFirst state (some false))
              (bit :: productFirstFrame first ++ remaining)
              stored aligned difference preserved output)
            (some
              (cfg .firstToken
                (storeFirst
                  (storeFirst state (some false))
                  (some bit))
                (productFirstFrame first ++ remaining)
                (bit :: stored) aligned difference preserved output))
            1 :=
        evalsToInTime_one machine.step
          (step_firstPayload
            (storeFirst state (some false))
            bit (productFirstFrame first ++ remaining)
            stored aligned difference preserved output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg .firstToken state
            (productFirstFrame (bit :: first) ++ remaining)
            stored aligned difference preserved output)
          (cfg .firstPayload
            (storeFirst state (some false))
            (bit :: productFirstFrame first ++ remaining)
            stored aligned difference preserved output)
          (some
            (cfg .firstToken
              (storeFirst
                (storeFirst state (some false))
                (some bit))
              (productFirstFrame first ++ remaining)
              (bit :: stored) aligned difference preserved output))
          tokenStep payloadStep
      have tailRun :=
        induction
          (storeFirst
            (storeFirst state (some false))
            (some bit))
          (bit :: stored)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 2 (2 * first.length + 1)
          (cfg .firstToken state
            (productFirstFrame (bit :: first) ++ remaining)
            stored aligned difference preserved output)
          (cfg .firstToken
            (storeFirst
              (storeFirst state (some false))
              (some bit))
            (productFirstFrame first ++ remaining)
            (bit :: stored) aligned difference preserved output)
          (some
            (cfg .align
              (storeFirst
                (storeFirst
                  (storeFirst state (some false))
                  (some bit))
                (some true))
              remaining
              (first.reverse ++ bit :: stored)
              aligned difference preserved output))
          (by simpa using firstTwo)
          tailRun
      convert complete using 1 <;>
        simp [storeFirst, List.reverse_cons,
          List.append_assoc] <;>
        omega

/-- Restore the parsed first word's little-endian order. -/
def align_evalsInTime
    (state : State)
    (input stored aligned difference preserved output :
      List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .align state input stored aligned difference preserved output)
      (some
        (cfg .columnFirst
          (storeFirst state none)
          input [] (stored.reverse ++ aligned)
          difference preserved output))
      (stored.length + 1) := by
  induction stored generalizing state aligned with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_align_nil state input aligned
            difference preserved output))
  | cons bit stored induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .align state input (bit :: stored) aligned
              difference preserved output)
            (some
              (cfg .align
                (storeFirst state (some bit))
                input stored (bit :: aligned)
                difference preserved output))
            1 :=
        evalsToInTime_one machine.step
          (step_align_cons state bit stored input aligned
            difference preserved output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          (cfg .align state input (bit :: stored) aligned
            difference preserved output)
          (cfg .align
            (storeFirst state (some bit))
            input stored (bit :: aligned)
            difference preserved output)
          (some
            (cfg .columnFirst
              (storeFirst
                (storeFirst state (some bit)) none)
              input []
              (stored.reverse ++ bit :: aligned)
              difference preserved output))
          firstStep
          (induction
            (storeFirst state (some bit))
            (bit :: aligned))
      convert complete using 1 <;>
        simp [storeFirst, List.reverse_cons,
          List.append_assoc]

/-- Parse and align a complete encoded product prefix in exactly `3m+2`
steps. -/
def prepare_evalsInTime
    (first second difference preserved output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .firstToken (columnState true)
        (productFirstFrame first ++ second)
        [] [] difference preserved output)
      (some
        (cfg .columnFirst (columnState true)
          second [] first difference preserved output))
      (3 * first.length + 2) := by
  have scan :=
    scanFirst_evalsInTime
      (columnState true)
      first second [] [] difference preserved output
  have align :=
    align_evalsInTime
      (storeFirst (columnState true) (some true))
      second first.reverse [] difference preserved output
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (2 * first.length + 1)
      (first.reverse.length + 1)
      (cfg .firstToken (columnState true)
        (productFirstFrame first ++ second)
        [] [] difference preserved output)
      (cfg .align
        (storeFirst (columnState true) (some true))
        second first.reverse [] difference preserved output)
      (some
        (cfg .columnFirst
          (storeFirst
            (storeFirst (columnState true) (some true))
            none)
          second [] (first.reverse.reverse ++ [])
          difference preserved output))
      (by simpa using scan)
      align
  convert complete using 1 <;>
    simp [storeFirst, columnState] <;>
    omega

/-! ## Exact difference-building run with backup retention -/

/-- The guarded mode uses the same two transitions per nonterminal column as
ordinary subtraction. -/
abbrev buildTime : List Bool → List Bool → ℕ :=
  TM2BinarySubtraction.buildTime

/-- Scan every padded column, retaining an order-restorable copy of the
second word and accumulating the reversed raw difference. -/
def build_evalsInTime
    (borrow : Bool)
    (first second difference preserved output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .columnFirst (columnState borrow)
        second [] first difference preserved output)
      (some
        (cfg .columnFirst
          (columnState
            (binaryBorrowOut borrow first second))
          [] [] []
          ((binaryDifferenceBits borrow first second).reverse ++
            difference)
          (second.reverse ++ preserved)
          output))
      (buildTime first second) :=
  match first, second with
  | [], [] => by
      simpa [buildTime, TM2BinarySubtraction.buildTime,
        binaryBorrowOut, binaryDifferenceBits_nil_nil] using
        StateTransition.EvalsToInTime.refl machine.step
          (cfg .columnFirst (columnState borrow)
            [] [] [] difference preserved output)
  | first :: firsts, [] => by
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .columnFirst (columnState borrow)
              [] [] (first :: firsts) difference preserved output)
            (some
              (cfg .columnSecond
                { borrow := borrow
                  first := some first
                  second := none }
                [] [] firsts difference preserved output))
            1 :=
        evalsToInTime_one machine.step
          (step_columnFirst_cons borrow first
            firsts [] [] difference preserved output)
      have secondStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .columnSecond
              { borrow := borrow
                first := some first
                second := none }
              [] [] firsts difference preserved output)
            (some
              (cfg .columnFirst
                (columnState
                  (binaryBorrowStep borrow first false))
                [] [] firsts
                (binaryDifferenceBit borrow first false :: difference)
                preserved output))
            1 :=
        evalsToInTime_one machine.step
          (step_columnSecond_firstOnly borrow first firsts []
            difference preserved output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg .columnFirst (columnState borrow)
            [] [] (first :: firsts) difference preserved output)
          (cfg .columnSecond
            { borrow := borrow
              first := some first
              second := none }
            [] [] firsts difference preserved output)
          (some
            (cfg .columnFirst
              (columnState
                (binaryBorrowStep borrow first false))
              [] [] firsts
              (binaryDifferenceBit borrow first false :: difference)
              preserved output))
          firstStep secondStep
      have tailRun :=
        build_evalsInTime
          (binaryBorrowStep borrow first false)
          firsts []
          (binaryDifferenceBit borrow first false :: difference)
          preserved output
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 2 (buildTime firsts [])
          (cfg .columnFirst (columnState borrow)
            [] [] (first :: firsts) difference preserved output)
          (cfg .columnFirst
            (columnState
              (binaryBorrowStep borrow first false))
            [] [] firsts
            (binaryDifferenceBit borrow first false :: difference)
            preserved output)
          (some
            (cfg .columnFirst
              (columnState
                (binaryBorrowOut
                  (binaryBorrowStep borrow first false)
                  firsts []))
              [] [] []
              ((binaryDifferenceBits
                    (binaryBorrowStep borrow first false)
                    firsts []).reverse ++
                binaryDifferenceBit borrow first false :: difference)
              preserved output))
          (by simpa using firstTwo)
          tailRun
      simpa [buildTime, TM2BinarySubtraction.buildTime,
        binaryBorrowOut, binaryDifferenceBits_cons_nil,
        List.reverse_cons, List.append_assoc,
        Nat.add_comm] using complete
  | [], second :: seconds => by
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .columnFirst (columnState borrow)
              (second :: seconds) [] []
              difference preserved output)
            (some
              (cfg .columnSecond
                { borrow := borrow
                  first := none
                  second := none }
                (second :: seconds) [] []
                difference preserved output))
            1 :=
        evalsToInTime_one machine.step
          (step_columnFirst_nil borrow
            (second :: seconds) [] difference preserved output)
      have secondStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .columnSecond
              { borrow := borrow
                first := none
                second := none }
              (second :: seconds) [] []
              difference preserved output)
            (some
              (cfg .columnFirst
                (columnState
                  (binaryBorrowStep borrow false second))
                seconds [] []
                (binaryDifferenceBit borrow false second :: difference)
                (second :: preserved) output))
            1 :=
        evalsToInTime_one machine.step
          (step_columnSecond_secondOnly borrow second seconds []
            difference preserved output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg .columnFirst (columnState borrow)
            (second :: seconds) [] []
            difference preserved output)
          (cfg .columnSecond
            { borrow := borrow
              first := none
              second := none }
            (second :: seconds) [] []
            difference preserved output)
          (some
            (cfg .columnFirst
              (columnState
                (binaryBorrowStep borrow false second))
              seconds [] []
              (binaryDifferenceBit borrow false second :: difference)
              (second :: preserved) output))
          firstStep secondStep
      have tailRun :=
        build_evalsInTime
          (binaryBorrowStep borrow false second)
          [] seconds
          (binaryDifferenceBit borrow false second :: difference)
          (second :: preserved) output
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 2 (buildTime [] seconds)
          (cfg .columnFirst (columnState borrow)
            (second :: seconds) [] []
            difference preserved output)
          (cfg .columnFirst
            (columnState
              (binaryBorrowStep borrow false second))
            seconds [] []
            (binaryDifferenceBit borrow false second :: difference)
            (second :: preserved) output)
          (some
            (cfg .columnFirst
              (columnState
                (binaryBorrowOut
                  (binaryBorrowStep borrow false second)
                  [] seconds))
              [] [] []
              ((binaryDifferenceBits
                    (binaryBorrowStep borrow false second)
                    [] seconds).reverse ++
                binaryDifferenceBit borrow false second :: difference)
              (seconds.reverse ++ second :: preserved)
              output))
          (by simpa using firstTwo)
          tailRun
      simpa [buildTime, TM2BinarySubtraction.buildTime,
        binaryBorrowOut, binaryDifferenceBits_nil_cons,
        List.reverse_cons, List.append_assoc,
        Nat.add_comm] using complete
  | first :: firsts, second :: seconds => by
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .columnFirst (columnState borrow)
              (second :: seconds) []
              (first :: firsts) difference preserved output)
            (some
              (cfg .columnSecond
                { borrow := borrow
                  first := some first
                  second := none }
                (second :: seconds) []
                firsts difference preserved output))
            1 :=
        evalsToInTime_one machine.step
          (step_columnFirst_cons borrow first firsts
            (second :: seconds) []
            difference preserved output)
      have secondStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .columnSecond
              { borrow := borrow
                first := some first
                second := none }
              (second :: seconds) []
              firsts difference preserved output)
            (some
              (cfg .columnFirst
                (columnState
                  (binaryBorrowStep borrow first second))
                seconds [] firsts
                (binaryDifferenceBit borrow first second :: difference)
                (second :: preserved) output))
            1 :=
        evalsToInTime_one machine.step
          (step_columnSecond_both borrow first second
            firsts seconds [] difference preserved output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg .columnFirst (columnState borrow)
            (second :: seconds) []
            (first :: firsts) difference preserved output)
          (cfg .columnSecond
            { borrow := borrow
              first := some first
              second := none }
            (second :: seconds) []
            firsts difference preserved output)
          (some
            (cfg .columnFirst
              (columnState
                (binaryBorrowStep borrow first second))
              seconds [] firsts
              (binaryDifferenceBit borrow first second :: difference)
              (second :: preserved) output))
          firstStep secondStep
      have tailRun :=
        build_evalsInTime
          (binaryBorrowStep borrow first second)
          firsts seconds
          (binaryDifferenceBit borrow first second :: difference)
          (second :: preserved) output
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 2 (buildTime firsts seconds)
          (cfg .columnFirst (columnState borrow)
            (second :: seconds) []
            (first :: firsts) difference preserved output)
          (cfg .columnFirst
            (columnState
              (binaryBorrowStep borrow first second))
            seconds [] firsts
            (binaryDifferenceBit borrow first second :: difference)
            (second :: preserved) output)
          (some
            (cfg .columnFirst
              (columnState
                (binaryBorrowOut
                  (binaryBorrowStep borrow first second)
                  firsts seconds))
              [] [] []
              ((binaryDifferenceBits
                    (binaryBorrowStep borrow first second)
                    firsts seconds).reverse ++
                binaryDifferenceBit borrow first second :: difference)
              (seconds.reverse ++ second :: preserved)
              output))
          (by simpa using firstTwo)
          tailRun
      simpa [buildTime, TM2BinarySubtraction.buildTime,
        binaryBorrowOut, binaryDifferenceBits_cons_cons,
        List.reverse_cons, List.append_assoc,
        Nat.add_comm] using complete
termination_by
  first.length + second.length

/-! ## Exact terminal-phase runs -/

/-- Discard every wrapped difference digit, stopping at restoration. -/
def discard_evalsInTime
    (state : State)
    (stored preserved output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .discard state
        [] [] [] stored preserved output)
      (some
        (cfg .restore
          (storeFirst state none)
          [] [] [] [] preserved output))
      (stored.length + 1) := by
  induction stored generalizing state with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_discard_nil state preserved output))
  | cons bit stored induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .discard state
              [] [] [] (bit :: stored) preserved output)
            (some
              (cfg .discard
                (storeFirst state (some bit))
                [] [] [] stored preserved output))
            1 :=
        evalsToInTime_one machine.step
          (step_discard_cons state bit stored preserved output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          (cfg .discard state
            [] [] [] (bit :: stored) preserved output)
          (cfg .discard
            (storeFirst state (some bit))
            [] [] [] stored preserved output)
          (some
            (cfg .restore
              (storeFirst
                (storeFirst state (some bit)) none)
              [] [] [] [] preserved output))
          firstStep
          (induction (storeFirst state (some bit)))
      convert complete using 1 <;>
        simp [storeFirst, Nat.add_comm]

/-- Drop the backup word, stopping at canonical difference trimming. -/
def dropPreserved_evalsInTime
    (state : State)
    (difference preserved output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .dropPreserved state
        [] [] [] difference preserved output)
      (some
        (cfg .trim
          (storeFirst state none)
          [] [] [] difference [] output))
      (preserved.length + 1) := by
  induction preserved generalizing state with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_dropPreserved_nil state difference output))
  | cons bit preserved induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .dropPreserved state
              [] [] [] difference (bit :: preserved) output)
            (some
              (cfg .dropPreserved
                (storeFirst state (some bit))
                [] [] [] difference preserved output))
            1 :=
        evalsToInTime_one machine.step
          (step_dropPreserved_cons state bit
            difference preserved output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (preserved.length + 1)
          (cfg .dropPreserved state
            [] [] [] difference (bit :: preserved) output)
          (cfg .dropPreserved
            (storeFirst state (some bit))
            [] [] [] difference preserved output)
          (some
            (cfg .trim
              (storeFirst
                (storeFirst state (some bit)) none)
              [] [] [] difference [] output))
          firstStep
          (induction (storeFirst state (some bit)))
      convert complete using 1 <;>
        simp [storeFirst, Nat.add_comm]

/-- Emit a most-significant-first stored word while restoring little-endian
output order. -/
def emit_evalsInTime
    (state : State)
    (stored output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .emit state
        [] [] [] stored [] output)
      (some
        (Turing.haltList machine
          (stored.reverse ++ output)))
      (stored.length + 1) := by
  induction stored generalizing state output with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_emit_nil state output))
  | cons bit stored induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .emit state
              [] [] [] (bit :: stored) [] output)
            (some
              (cfg .emit
                (storeFirst state (some bit))
                [] [] [] stored [] (bit :: output)))
            1 :=
        evalsToInTime_one machine.step
          (step_emit_cons state bit stored output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          (cfg .emit state
            [] [] [] (bit :: stored) [] output)
          (cfg .emit
            (storeFirst state (some bit))
            [] [] [] stored [] (bit :: output))
          (some
            (Turing.haltList machine
              (stored.reverse ++ bit :: output)))
          firstStep
          (induction
            (storeFirst state (some bit))
            (bit :: output))
      convert complete using 1 <;>
        simp [List.reverse_cons,
          List.append_assoc, Nat.add_comm]

/-- Skip high zero bits, then emit the remaining canonical difference. -/
def trim_evalsInTime
    (state : State)
    (stored output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .trim state
        [] [] [] stored [] output)
      (some
        (Turing.haltList machine
          (canonicalLittleEndian stored.reverse ++ output)))
      (stored.length + 1) := by
  induction stored generalizing state with
  | nil =>
      simpa [canonicalLittleEndian] using
        (evalsToInTime_one machine.step
          (step_trim_nil state output))
  | cons bit stored induction =>
      cases bit with
      | false =>
          have firstStep :
              StateTransition.EvalsToInTime
                machine.step
                (cfg .trim state
                  [] [] [] (false :: stored) [] output)
                (some
                  (cfg .trim
                    (storeFirst state (some false))
                    [] [] [] stored [] output))
                1 :=
            evalsToInTime_one machine.step
              (step_trim_false state stored output)
          have complete :=
            StateTransition.EvalsToInTime.trans
              machine.step 1 (stored.length + 1)
              (cfg .trim state
                [] [] [] (false :: stored) [] output)
              (cfg .trim
                (storeFirst state (some false))
                [] [] [] stored [] output)
              (some
                (Turing.haltList machine
                  (canonicalLittleEndian stored.reverse ++ output)))
              firstStep
              (induction (storeFirst state (some false)))
          convert complete using 1 <;>
            simp [List.reverse_cons, Nat.add_comm]
      | true =>
          have firstStep :
              StateTransition.EvalsToInTime
                machine.step
                (cfg .trim state
                  [] [] [] (true :: stored) [] output)
                (some
                  (cfg .emit
                    (storeFirst state (some true))
                    [] [] [] stored [] (true :: output)))
                1 :=
            evalsToInTime_one machine.step
              (step_trim_true state stored output)
          have complete :=
            StateTransition.EvalsToInTime.trans
              machine.step 1 (stored.length + 1)
              (cfg .trim state
                [] [] [] (true :: stored) [] output)
              (cfg .emit
                (storeFirst state (some true))
                [] [] [] stored [] (true :: output))
              (some
                (Turing.haltList machine
                  (stored.reverse ++ true :: output)))
              firstStep
              (emit_evalsInTime
                (storeFirst state (some true))
                stored (true :: output))
          convert complete using 1 <;>
            simp [List.reverse_cons,
              List.append_assoc, Nat.add_comm]

/-- Restore the saved second word literally. -/
def restore_evalsInTime
    (state : State)
    (stored output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .restore state
        [] [] [] [] stored output)
      (some
        (Turing.haltList machine
          (stored.reverse ++ output)))
      (stored.length + 1) := by
  induction stored generalizing state output with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_restore_nil state output))
  | cons bit stored induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .restore state
              [] [] [] [] (bit :: stored) output)
            (some
              (cfg .restore
                (storeFirst state (some bit))
                [] [] [] [] stored (bit :: output)))
            1 :=
        evalsToInTime_one machine.step
          (step_restore_cons state bit stored output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          (cfg .restore state
            [] [] [] [] (bit :: stored) output)
          (cfg .restore
            (storeFirst state (some bit))
            [] [] [] [] stored (bit :: output))
          (some
            (Turing.haltList machine
              (stored.reverse ++ bit :: output)))
          firstStep
          (induction
            (storeFirst state (some bit))
            (bit :: output))
      convert complete using 1 <;>
        simp [List.reverse_cons,
          List.append_assoc, Nat.add_comm]

/-! ## Finalisation -/

/-- Semantic terminal word selected by the final borrow. -/
def finishWord
    (finalBorrow : Bool)
    (digits original : List Bool) : List Bool :=
  if finalBorrow then
    original
  else
    canonicalLittleEndian digits

/-- Route an exhausted scan through the successful-difference or
underflow-restoration branch and halt. -/
def finish_evalsInTime
    (finalBorrow : Bool)
    (digits original output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .columnFirst (columnState finalBorrow)
        [] [] [] digits.reverse original.reverse output)
      (some
        (Turing.haltList machine
          (finishWord finalBorrow digits original ++ output)))
      (digits.length + original.length + 4) := by
  cases finalBorrow with
  | false =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .columnFirst (columnState false)
              [] [] [] digits.reverse original.reverse output)
            (some
              (cfg .columnSecond
                { borrow := false
                  first := none
                  second := none }
                [] [] [] digits.reverse original.reverse output))
            1 :=
        evalsToInTime_one machine.step
          (step_columnFirst_nil false [] []
            digits.reverse original.reverse output)
      have routeStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .columnSecond
              { borrow := false
                first := none
                second := none }
              [] [] [] digits.reverse original.reverse output)
            (some
              (cfg .dropPreserved
                { borrow := false
                  first := none
                  second := none }
                [] [] [] digits.reverse original.reverse output))
            1 :=
        evalsToInTime_one machine.step
          (step_columnSecond_finish_noBorrow
            digits.reverse original.reverse output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg .columnFirst (columnState false)
            [] [] [] digits.reverse original.reverse output)
          (cfg .columnSecond
            { borrow := false
              first := none
              second := none }
            [] [] [] digits.reverse original.reverse output)
          (some
            (cfg .dropPreserved
              { borrow := false
                first := none
                second := none }
              [] [] [] digits.reverse original.reverse output))
          firstStep routeStep
      have dropped :=
        dropPreserved_evalsInTime
          { borrow := false
            first := none
            second := none }
          digits.reverse original.reverse output
      have firstThree :=
        StateTransition.EvalsToInTime.trans
          machine.step 2 (original.reverse.length + 1)
          (cfg .columnFirst (columnState false)
            [] [] [] digits.reverse original.reverse output)
          (cfg .dropPreserved
            { borrow := false
              first := none
              second := none }
            [] [] [] digits.reverse original.reverse output)
          (some
            (cfg .trim
              (storeFirst
                { borrow := false
                  first := none
                  second := none }
                none)
              [] [] [] digits.reverse [] output))
          (by simpa using firstTwo)
          dropped
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step
          (2 + (original.reverse.length + 1))
          (digits.reverse.length + 1)
          (cfg .columnFirst (columnState false)
            [] [] [] digits.reverse original.reverse output)
          (cfg .trim
            (storeFirst
              { borrow := false
                first := none
                second := none }
              none)
            [] [] [] digits.reverse [] output)
          (some
            (Turing.haltList machine
              (canonicalLittleEndian digits.reverse.reverse ++ output)))
          (by simpa [Nat.add_comm] using firstThree)
          (trim_evalsInTime
            (storeFirst
              { borrow := false
                first := none
                second := none }
              none)
            digits.reverse output)
      convert complete using 1 <;>
        simp [finishWord] <;>
        omega
  | true =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .columnFirst (columnState true)
              [] [] [] digits.reverse original.reverse output)
            (some
              (cfg .columnSecond
                { borrow := true
                  first := none
                  second := none }
                [] [] [] digits.reverse original.reverse output))
            1 :=
        evalsToInTime_one machine.step
          (step_columnFirst_nil true [] []
            digits.reverse original.reverse output)
      have routeStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .columnSecond
              { borrow := true
                first := none
                second := none }
              [] [] [] digits.reverse original.reverse output)
            (some
              (cfg .discard
                { borrow := true
                  first := none
                  second := none }
                [] [] [] digits.reverse original.reverse output))
            1 :=
        evalsToInTime_one machine.step
          (step_columnSecond_finish_borrow
            digits.reverse original.reverse output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg .columnFirst (columnState true)
            [] [] [] digits.reverse original.reverse output)
          (cfg .columnSecond
            { borrow := true
              first := none
              second := none }
            [] [] [] digits.reverse original.reverse output)
          (some
            (cfg .discard
              { borrow := true
                first := none
                second := none }
              [] [] [] digits.reverse original.reverse output))
          firstStep routeStep
      have discarded :=
        discard_evalsInTime
          { borrow := true
            first := none
            second := none }
          digits.reverse original.reverse output
      have firstThree :=
        StateTransition.EvalsToInTime.trans
          machine.step 2 (digits.reverse.length + 1)
          (cfg .columnFirst (columnState true)
            [] [] [] digits.reverse original.reverse output)
          (cfg .discard
            { borrow := true
              first := none
              second := none }
            [] [] [] digits.reverse original.reverse output)
          (some
            (cfg .restore
              (storeFirst
                { borrow := true
                  first := none
                  second := none }
                none)
              [] [] [] [] original.reverse output))
          (by simpa using firstTwo)
          discarded
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step
          (2 + (digits.reverse.length + 1))
          (original.reverse.length + 1)
          (cfg .columnFirst (columnState true)
            [] [] [] digits.reverse original.reverse output)
          (cfg .restore
            (storeFirst
              { borrow := true
                first := none
                second := none }
              none)
            [] [] [] [] original.reverse output)
          (some
            (Turing.haltList machine
              (original.reverse.reverse ++ output)))
          (by simpa [Nat.add_comm] using firstThree)
          (restore_evalsInTime
            (storeFirst
              { borrow := true
                first := none
                second := none }
              none)
            original.reverse output)
      convert complete using 1 <;>
        simp [finishWord] <;>
        omega

/-! ## Complete exact run and standard endpoint -/

/-- Total exact running time of guarded raw-word reflection. -/
def reflectionTime
    (first second : List Bool) : ℕ :=
  3 * first.length + 2 +
    buildTime first second +
    (binaryDifferenceBits true first second).length +
    second.length + 4

/-- Semantic guarded operation on arbitrary little-endian words.  The
out-of-range branch preserves the second word literally, including
noncanonical high zeros. -/
def guardedReflectionWords
    (words : List Bool × List Bool) : List Bool :=
  finishWord
    (binaryBorrowOut true words.1 words.2)
    (binaryDifferenceBits true words.1 words.2)
    words.2

/-- Complete exact run under Undec.Core.Holant's self-delimiting raw-word product
encoding. -/
def guardedReflectionWords_evalsInTime
    (first second : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (Turing.initList machine
        ((prodBitEncoding
            bitstringEncoding bitstringEncoding).encode
          (first, second)))
      (some
        (Turing.haltList machine
          (bitstringEncoding.encode
            (guardedReflectionWords (first, second)))))
      (reflectionTime first second) := by
  rw [initList_eq_cfg]
  have preparation :=
    prepare_evalsInTime first second [] [] []
  have build :=
    build_evalsInTime true first second [] [] []
  let digits :=
    binaryDifferenceBits true first second
  let finalBorrow :=
    binaryBorrowOut true first second
  have finish :=
    finish_evalsInTime finalBorrow digits second []
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (3 * first.length + 2)
      (buildTime first second)
      (cfg .firstToken (columnState true)
        (productFirstFrame first ++ second)
        [] [] [] [] [])
      (cfg .columnFirst (columnState true)
        second [] first [] [] [])
      (some
        (cfg .columnFirst
          (columnState finalBorrow)
          [] [] [] (digits.reverse ++ [])
          (second.reverse ++ []) []))
      preparation
      (by simpa [digits, finalBorrow] using build)
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (3 * first.length + 2 + buildTime first second)
      (digits.length + second.length + 4)
      (cfg .firstToken (columnState true)
        (productFirstFrame first ++ second)
        [] [] [] [] [])
      (cfg .columnFirst (columnState finalBorrow)
        [] [] [] digits.reverse second.reverse [])
      (some
        (Turing.haltList machine
          (finishWord finalBorrow digits second ++ [])))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstTwo)
      finish
  convert complete using 1 <;>
    simp [prodBitEncoding_encode,
      bitstringEncoding_encode,
      guardedReflectionWords,
      reflectionTime, digits, finalBorrow,
      Nat.add_comm, Nat.add_left_comm,
      Nat.add_assoc]

/-- Difference construction still takes exactly two transitions per emitted
raw digit. -/
theorem buildTime_eq_two_mul_length
    (borrow : Bool)
    (first second : List Bool) :
    buildTime first second =
      2 *
        (binaryDifferenceBits borrow first second).length :=
  TM2BinarySubtraction.buildTime_eq_two_mul_length
    borrow first second

/-- The complete guarded run fits `4X+2` in self-delimiting encoded input
length. -/
theorem reflectionTime_le
    (first second : List Bool) :
    reflectionTime first second ≤
      4 *
          (prodBitEncoding
              bitstringEncoding bitstringEncoding).size
            (first, second) +
        2 := by
  have build :=
    buildTime_eq_two_mul_length
      true first second
  have digits :=
    binaryDifferenceBits_length_le
      true first second
  simp only [prodBitEncoding_size,
    bitstringEncoding_size]
  unfold reflectionTime
  omega

/-- Guarded reflection output is no longer than its encoded raw-word pair
input. -/
theorem guardedReflectionWords_size_le
    (words : List Bool × List Bool) :
    bitstringEncoding.size
        (guardedReflectionWords words) ≤
      (prodBitEncoding
        bitstringEncoding bitstringEncoding).size words := by
  rcases words with ⟨first, second⟩
  by_cases hborrow :
      binaryBorrowOut true first second = true
  · simp [guardedReflectionWords, finishWord,
      hborrow, bitstringEncoding_size,
      prodBitEncoding_size]
  · have hfalse :
        binaryBorrowOut true first second = false := by
      cases h : binaryBorrowOut true first second
      · rfl
      · exact (hborrow h).elim
    have digits :=
      binaryDifferenceBits_length_le
        true first second
    have canonical :=
      canonicalLittleEndian_length_le
        (binaryDifferenceBits true first second)
    simp only [guardedReflectionWords, finishWord,
      hfalse, Bool.false_eq_true, ↓reduceIte,
      bitstringEncoding_size,
      prodBitEncoding_size]
    omega

/-- Raw-word guarded reflection has polynomial output size. -/
theorem guardedReflectionWords_polynomialOutputSize :
    PolynomialOutputSize
      (prodBitEncoding
        bitstringEncoding bitstringEncoding)
      bitstringEncoding
      guardedReflectionWords := by
  refine ⟨1, 1, ?_⟩
  intro words
  have bound :=
    guardedReflectionWords_size_le words
  simpa using bound.trans
    (Nat.le_add_right
      ((prodBitEncoding
        bitstringEncoding bitstringEncoding).size words)
      1)

/-- Explicit standard-machine witness for raw guarded reflection. -/
noncomputable def guardedReflectionWordsPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      (prodBitEncoding
        bitstringEncoding bitstringEncoding).encode
      bitstringEncoding.encode
      guardedReflectionWords where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 4 * Polynomial.X + 2
  outputsFun words := by
    rcases words with ⟨first, second⟩
    unfold Turing.TM2OutputsInTime
    have run :=
      EvalsToInTime.mono
        (secondBound :=
          Polynomial.eval
            ((prodBitEncoding
                bitstringEncoding bitstringEncoding).encode
              (first, second)).length
            (4 * Polynomial.X + 2))
        (guardedReflectionWords_evalsInTime first second)
        (by
          simp only [Polynomial.eval_add,
            Polynomial.eval_mul,
            Polynomial.eval_ofNat,
            Polynomial.eval_X]
          simpa [BitEncoding.size] using
            reflectionTime_le first second)
    convert run using 1 <;> simp

/-- Little-endian guarded reflection reaches Undec.Core.Holant's standard
polynomial-time endpoint. -/
theorem guardedReflectionWords_polytime :
    PolytimeComputable
      (prodBitEncoding
        bitstringEncoding bitstringEncoding)
      bitstringEncoding
      guardedReflectionWords :=
  ⟨guardedReflectionWordsPolytimeWitness⟩

end Undec.Core.Holant.Complexity.TM2BinaryGuardedReflection
