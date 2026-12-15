module

public import Undec.Core.Holant.Complexity.TM2.BinaryGuardedReflection

/-!
# Reflection of one encoded boundary attachment

This module implements the complete raw-word transformation underlying
`reverseBoundaryAttachment`.  The second input word is inspected in its
least-significant position:

* the empty word is zero and is returned unchanged;
* a leading `false` is an internal-vertex tag and the complete word is copied
  unchanged;
* a leading `true` is a boundary tag.  Its tail is guarded-reflected below
  the first input word, and the leading `true` is restored.

Thus malformed out-of-range boundary labels are retained literally, while
in-range labels are reflected.  The machine reuses the shared product parser,
alignment, borrow, trim, and restore finite-control architecture, but its
parity routing and even-word copy path are audited here independently.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryAttachmentReflection

open Turing
open Undec.Core.Holant.Complexity.TM2Run
open Undec.Core.Holant.Complexity.TM2BinaryComparison

/-- Shared binary-product machine in encoded-attachment mode. -/
abbrev machine : Turing.FinTM2 :=
  machineFor .reflectAttachment

/-- Complete six-stack invariant. -/
abbrev attachmentStacks
    (input reverse aligned difference preserved output :
      List Bool) :
    ∀ stack : Stack, List (machine.Γ stack) :=
  TM2BinaryGuardedReflection.reflectionStacks
    input reverse aligned difference preserved output

@[simp]
theorem attachmentStacks_update_input
    (input replacement reverse aligned difference preserved output :
      List Bool) :
    Function.update
        (attachmentStacks input reverse aligned difference preserved output)
        .input replacement =
      attachmentStacks replacement reverse aligned difference preserved output :=
  TM2BinaryGuardedReflection.reflectionStacks_update_input
    input replacement reverse aligned difference preserved output

@[simp]
theorem attachmentStacks_update_reverse
    (input reverse replacement aligned difference preserved output :
      List Bool) :
    Function.update
        (attachmentStacks input reverse aligned difference preserved output)
        .reverse replacement =
      attachmentStacks input replacement aligned difference preserved output :=
  TM2BinaryGuardedReflection.reflectionStacks_update_reverse
    input reverse replacement aligned difference preserved output

@[simp]
theorem attachmentStacks_update_aligned
    (input reverse aligned replacement difference preserved output :
      List Bool) :
    Function.update
        (attachmentStacks input reverse aligned difference preserved output)
        .aligned replacement =
      attachmentStacks input reverse replacement difference preserved output :=
  TM2BinaryGuardedReflection.reflectionStacks_update_aligned
    input reverse aligned replacement difference preserved output

@[simp]
theorem attachmentStacks_update_difference
    (input reverse aligned difference replacement preserved output :
      List Bool) :
    Function.update
        (attachmentStacks input reverse aligned difference preserved output)
        .difference replacement =
      attachmentStacks input reverse aligned replacement preserved output :=
  TM2BinaryGuardedReflection.reflectionStacks_update_difference
    input reverse aligned difference replacement preserved output

@[simp]
theorem attachmentStacks_update_preserved
    (input reverse aligned difference preserved replacement output :
      List Bool) :
    Function.update
        (attachmentStacks input reverse aligned difference preserved output)
        .preserved replacement =
      attachmentStacks input reverse aligned difference replacement output :=
  TM2BinaryGuardedReflection.reflectionStacks_update_preserved
    input reverse aligned difference preserved replacement output

@[simp]
theorem attachmentStacks_update_output
    (input reverse aligned difference preserved output replacement :
      List Bool) :
    Function.update
        (attachmentStacks input reverse aligned difference preserved output)
        .output replacement =
      attachmentStacks input reverse aligned difference preserved replacement :=
  TM2BinaryGuardedReflection.reflectionStacks_update_output
    input reverse aligned difference preserved output replacement

/-- An attachment-reflection configuration exposing every work stack. -/
def cfg
    (label : Label)
    (state : State)
    (input reverse aligned difference preserved output :
      List Bool) :
    machine.Cfg where
  l := some label
  var := state
  stk :=
    attachmentStacks
      input reverse aligned difference preserved output

/-- Standard initial attachment-reflection configuration. -/
theorem initList_eq_cfg
    (word : List Bool) :
    Turing.initList machine word =
      cfg .firstToken (columnState true)
        word [] [] [] [] [] := by
  unfold Turing.initList cfg attachmentStacks
    machine machineFor Operation.initialBorrow
  congr 1
  funext stack
  cases stack <;> rfl

/-! ## Local parser, parity, and copy transitions -/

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
    machine, machineFor, cfg, attachmentStacks,
    TM2BinaryGuardedReflection.reflectionStacks,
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
    machine, machineFor, cfg, attachmentStacks,
    TM2BinaryGuardedReflection.reflectionStacks,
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
    machine, machineFor, cfg, attachmentStacks,
    TM2BinaryGuardedReflection.reflectionStacks,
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
    machine, machineFor, cfg, attachmentStacks,
    TM2BinaryGuardedReflection.reflectionStacks,
    storeFirst]
  rfl

theorem step_align_nil
    (state : State)
    (input aligned difference preserved output : List Bool) :
    machine.step
        (cfg .align state input
          [] aligned difference preserved output) =
      some
        (cfg .parity
          (storeFirst state none)
          input [] aligned difference preserved output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, attachmentStacks,
    TM2BinaryGuardedReflection.reflectionStacks,
    storeFirst]
  rfl

/-- Empty second word represents zero and halts unchanged. -/
theorem step_parity_nil
    (state : State)
    (reverse aligned difference preserved output : List Bool) :
    machine.step
        (cfg .parity state
          [] reverse aligned difference preserved output) =
      some
        (cfg .dropAligned
          (storeSecond state none)
          [] reverse aligned difference preserved output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor,
    cfg, attachmentStacks,
    TM2BinaryGuardedReflection.reflectionStacks,
    storeSecond]
  rfl

/-- A leading zero starts the exact even-word copy path. -/
theorem step_parity_false
    (state : State)
    (remaining reverse aligned difference preserved output :
      List Bool) :
    machine.step
        (cfg .parity state
          (false :: remaining)
          reverse aligned difference preserved output) =
      some
        (cfg .copyInput
          (storeSecond state (some false))
          remaining reverse aligned difference
          (false :: preserved) output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, attachmentStacks,
    TM2BinaryGuardedReflection.reflectionStacks,
    storeSecond]
  rfl

/-- A leading one consumes the boundary tag and starts guarded reflection of
the remaining boundary-index word. -/
theorem step_parity_true
    (state : State)
    (remaining reverse aligned difference preserved output :
      List Bool) :
    machine.step
        (cfg .parity state
          (true :: remaining)
          reverse aligned difference preserved output) =
      some
        (cfg .columnFirst (columnState true)
          remaining reverse aligned difference preserved output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, attachmentStacks,
    TM2BinaryGuardedReflection.reflectionStacks,
    storeSecond, columnState,
    Operation.initialBorrow]
  rfl

theorem step_copyInput_cons
    (state : State)
    (bit : Bool)
    (remaining reverse aligned difference preserved output :
      List Bool) :
    machine.step
        (cfg .copyInput state
          (bit :: remaining)
          reverse aligned difference preserved output) =
      some
        (cfg .copyInput
          (storeSecond state (some bit))
          remaining reverse aligned difference
          (bit :: preserved) output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, attachmentStacks,
    TM2BinaryGuardedReflection.reflectionStacks,
    storeSecond]
  rfl

theorem step_copyInput_nil
    (state : State)
    (reverse aligned difference preserved output : List Bool) :
    machine.step
        (cfg .copyInput state
          [] reverse aligned difference preserved output) =
      some
        (cfg .dropAligned
          (storeSecond state none)
          [] reverse aligned difference preserved output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, attachmentStacks,
    TM2BinaryGuardedReflection.reflectionStacks,
    storeSecond]
  rfl

theorem step_dropAligned_cons
    (state : State)
    (bit : Bool)
    (remaining difference preserved output : List Bool) :
    machine.step
        (cfg .dropAligned state
          [] [] (bit :: remaining)
          difference preserved output) =
      some
        (cfg .dropAligned
          (storeFirst state (some bit))
          [] [] remaining difference preserved output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, attachmentStacks,
    TM2BinaryGuardedReflection.reflectionStacks,
    storeFirst]
  rfl

theorem step_dropAligned_nil
    (state : State)
    (difference preserved output : List Bool) :
    machine.step
        (cfg .dropAligned state
          [] [] [] difference preserved output) =
      some
        (cfg .copyRestore
          (storeFirst state none)
          [] [] [] difference preserved output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, attachmentStacks,
    TM2BinaryGuardedReflection.reflectionStacks,
    storeFirst]
  rfl

theorem step_copyRestore_cons
    (state : State)
    (bit : Bool)
    (remaining output : List Bool) :
    machine.step
        (cfg .copyRestore state
          [] [] [] [] (bit :: remaining) output) =
      some
        (cfg .copyRestore
          (storeFirst state (some bit))
          [] [] [] [] remaining (bit :: output)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, attachmentStacks,
    TM2BinaryGuardedReflection.reflectionStacks,
    storeFirst]
  rfl

theorem step_copyRestore_nil
    (state : State)
    (output : List Bool) :
    machine.step
        (cfg .copyRestore state
          [] [] [] [] [] output) =
      some (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    Turing.haltList, machine, machineFor,
    cfg, attachmentStacks,
    TM2BinaryGuardedReflection.reflectionStacks,
    storeFirst, Operation.initialBorrow]
  congr 2
  funext stack
  cases stack <;> rfl

/-! ## Local guarded-reflection transitions for odd words -/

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
    machine, machineFor, cfg, attachmentStacks,
    TM2BinaryGuardedReflection.reflectionStacks,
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
    machine, machineFor, cfg, attachmentStacks,
    TM2BinaryGuardedReflection.reflectionStacks,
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
    machine, machineFor, cfg, attachmentStacks,
    TM2BinaryGuardedReflection.reflectionStacks,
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
    machine, machineFor, cfg, attachmentStacks,
    TM2BinaryGuardedReflection.reflectionStacks,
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
    machine, machineFor, cfg, attachmentStacks,
    TM2BinaryGuardedReflection.reflectionStacks,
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
    machine, machineFor, cfg, attachmentStacks,
    TM2BinaryGuardedReflection.reflectionStacks,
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
    machine, machineFor, cfg, attachmentStacks,
    TM2BinaryGuardedReflection.reflectionStacks,
    storeSecond]
  rfl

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
    machine, machineFor, cfg, attachmentStacks,
    TM2BinaryGuardedReflection.reflectionStacks,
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
    machine, machineFor, cfg, attachmentStacks,
    TM2BinaryGuardedReflection.reflectionStacks,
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
    machine, machineFor, cfg, attachmentStacks,
    TM2BinaryGuardedReflection.reflectionStacks,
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
    machine, machineFor, cfg, attachmentStacks,
    TM2BinaryGuardedReflection.reflectionStacks,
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
    machine, machineFor, cfg, attachmentStacks,
    TM2BinaryGuardedReflection.reflectionStacks,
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
    machine, machineFor, cfg, attachmentStacks,
    TM2BinaryGuardedReflection.reflectionStacks,
    storeFirst]
  rfl

/-- Finishing a successful difference restores the odd boundary tag. -/
theorem step_trim_nil
    (state : State)
    (output : List Bool) :
    machine.step
        (cfg .trim state
          [] [] [] [] [] output) =
      some (Turing.haltList machine (true :: output)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    Turing.haltList, machine, machineFor,
    cfg, attachmentStacks,
    TM2BinaryGuardedReflection.reflectionStacks,
    storeFirst, Operation.initialBorrow]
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
    machine, machineFor, cfg, attachmentStacks,
    TM2BinaryGuardedReflection.reflectionStacks,
    storeFirst]
  rfl

/-- Finishing emitted difference digits restores the odd boundary tag. -/
theorem step_emit_nil
    (state : State)
    (output : List Bool) :
    machine.step
        (cfg .emit state
          [] [] [] [] [] output) =
      some (Turing.haltList machine (true :: output)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    Turing.haltList, machine, machineFor,
    cfg, attachmentStacks,
    TM2BinaryGuardedReflection.reflectionStacks,
    storeFirst, Operation.initialBorrow]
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
    machine, machineFor, cfg, attachmentStacks,
    TM2BinaryGuardedReflection.reflectionStacks,
    storeFirst]
  rfl

/-- Restoring an out-of-range index also restores the odd boundary tag. -/
theorem step_restore_nil
    (state : State)
    (output : List Bool) :
    machine.step
        (cfg .restore state
          [] [] [] [] [] output) =
      some (Turing.haltList machine (true :: output)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    Turing.haltList, machine, machineFor,
    cfg, attachmentStacks,
    TM2BinaryGuardedReflection.reflectionStacks,
    storeFirst, Operation.initialBorrow]
  congr 2
  funext stack
  cases stack <;> rfl

/-! ## Exact parsing, alignment, and copy runs -/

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

def align_evalsInTime
    (state : State)
    (input stored aligned difference preserved output :
      List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .align state input stored aligned difference preserved output)
      (some
        (cfg .parity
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
            (cfg .parity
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

def prepare_evalsInTime
    (first second difference preserved output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .firstToken (columnState true)
        (productFirstFrame first ++ second)
        [] [] difference preserved output)
      (some
        (cfg .parity (columnState true)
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
        (cfg .parity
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

/-- Copy the remaining even word onto reversing storage. -/
def copyInput_evalsInTime
    (state : State)
    (input aligned difference preserved output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .copyInput state
        input [] aligned difference preserved output)
      (some
        (cfg .dropAligned
          (storeSecond state none)
          [] [] aligned difference
          (input.reverse ++ preserved) output))
      (input.length + 1) := by
  induction input generalizing state preserved with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_copyInput_nil state
            [] aligned difference preserved output))
  | cons bit input induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .copyInput state
              (bit :: input) [] aligned difference preserved output)
            (some
              (cfg .copyInput
                (storeSecond state (some bit))
                input [] aligned difference
                (bit :: preserved) output))
            1 :=
        evalsToInTime_one machine.step
          (step_copyInput_cons state bit input
            [] aligned difference preserved output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (input.length + 1)
          (cfg .copyInput state
            (bit :: input) [] aligned difference preserved output)
          (cfg .copyInput
            (storeSecond state (some bit))
            input [] aligned difference
            (bit :: preserved) output)
          (some
            (cfg .dropAligned
              (storeSecond
                (storeSecond state (some bit)) none)
              [] [] aligned difference
              (input.reverse ++ bit :: preserved) output))
          firstStep
          (induction
            (storeSecond state (some bit))
            (bit :: preserved))
      convert complete using 1 <;>
        simp [storeSecond, List.reverse_cons,
          List.append_assoc, Nat.add_comm]

/-- Discard the unused first word on the zero/even branch. -/
def dropAligned_evalsInTime
    (state : State)
    (aligned difference preserved output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .dropAligned state
        [] [] aligned difference preserved output)
      (some
        (cfg .copyRestore
          (storeFirst state none)
          [] [] [] difference preserved output))
      (aligned.length + 1) := by
  induction aligned generalizing state with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_dropAligned_nil state difference preserved output))
  | cons bit aligned induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .dropAligned state
              [] [] (bit :: aligned) difference preserved output)
            (some
              (cfg .dropAligned
                (storeFirst state (some bit))
                [] [] aligned difference preserved output))
            1 :=
        evalsToInTime_one machine.step
          (step_dropAligned_cons state bit aligned
            difference preserved output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (aligned.length + 1)
          (cfg .dropAligned state
            [] [] (bit :: aligned) difference preserved output)
          (cfg .dropAligned
            (storeFirst state (some bit))
            [] [] aligned difference preserved output)
          (some
            (cfg .copyRestore
              (storeFirst
                (storeFirst state (some bit)) none)
              [] [] [] difference preserved output))
          firstStep
          (induction (storeFirst state (some bit)))
      convert complete using 1 <;>
        simp [storeFirst, Nat.add_comm]

/-- Restore a copied even word in its original little-endian order. -/
def copyRestore_evalsInTime
    (state : State)
    (stored output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .copyRestore state
        [] [] [] [] stored output)
      (some
        (Turing.haltList machine
          (stored.reverse ++ output)))
      (stored.length + 1) := by
  induction stored generalizing state output with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_copyRestore_nil state output))
  | cons bit stored induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .copyRestore state
              [] [] [] [] (bit :: stored) output)
            (some
              (cfg .copyRestore
                (storeFirst state (some bit))
                [] [] [] [] stored (bit :: output)))
            1 :=
        evalsToInTime_one machine.step
          (step_copyRestore_cons state bit stored output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          (cfg .copyRestore state
            [] [] [] [] (bit :: stored) output)
          (cfg .copyRestore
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

/-! ## Exact guarded difference-building run -/

abbrev buildTime : List Bool → List Bool → ℕ :=
  TM2BinarySubtraction.buildTime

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

/-! ## Exact odd-branch finalisation -/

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

def emit_evalsInTime
    (state : State)
    (stored output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .emit state
        [] [] [] stored [] output)
      (some
        (Turing.haltList machine
          (true :: (stored.reverse ++ output))))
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
              (true :: (stored.reverse ++ bit :: output))))
          firstStep
          (induction
            (storeFirst state (some bit))
            (bit :: output))
      convert complete using 1 <;>
        simp [List.reverse_cons,
          List.append_assoc, Nat.add_comm]

def trim_evalsInTime
    (state : State)
    (stored output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .trim state
        [] [] [] stored [] output)
      (some
        (Turing.haltList machine
          (true ::
            (canonicalLittleEndian stored.reverse ++ output))))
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
                  (true ::
                    (canonicalLittleEndian stored.reverse ++ output))))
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
                  (true :: (stored.reverse ++ true :: output))))
              firstStep
              (emit_evalsInTime
                (storeFirst state (some true))
                stored (true :: output))
          convert complete using 1 <;>
            simp [List.reverse_cons,
              List.append_assoc, Nat.add_comm]

def restore_evalsInTime
    (state : State)
    (stored output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .restore state
        [] [] [] [] stored output)
      (some
        (Turing.haltList machine
          (true :: (stored.reverse ++ output))))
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
              (true :: (stored.reverse ++ bit :: output))))
          firstStep
          (induction
            (storeFirst state (some bit))
            (bit :: output))
      convert complete using 1 <;>
        simp [List.reverse_cons,
          List.append_assoc, Nat.add_comm]

/-- Odd-tagged terminal word selected by the final borrow. -/
def finishOddWord
    (finalBorrow : Bool)
    (digits original : List Bool) : List Bool :=
  true ::
    if finalBorrow then
      original
    else
      canonicalLittleEndian digits

def finishOdd_evalsInTime
    (finalBorrow : Bool)
    (digits original output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .columnFirst (columnState finalBorrow)
        [] [] [] digits.reverse original.reverse output)
      (some
        (Turing.haltList machine
          (finishOddWord finalBorrow digits original ++ output)))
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
              (true ::
                (canonicalLittleEndian digits.reverse.reverse ++ output))))
          (by simpa [Nat.add_comm] using firstThree)
          (trim_evalsInTime
            (storeFirst
              { borrow := false
                first := none
                second := none }
              none)
            digits.reverse output)
      convert complete using 1 <;>
        simp [finishOddWord] <;>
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
              (true :: (original.reverse.reverse ++ output))))
          (by simpa [Nat.add_comm] using firstThree)
          (restore_evalsInTime
            (storeFirst
              { borrow := true
                first := none
                second := none }
              none)
            original.reverse output)
      convert complete using 1 <;>
        simp [finishOddWord] <;>
        omega

/-! ## Exact parity branches -/

/-- Exact zero branch after product preparation. -/
def zeroBranch_evalsInTime
    (state : State)
    (aligned : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .parity state
        [] [] aligned [] [] [])
      (some (Turing.haltList machine []))
      (aligned.length + 3) := by
  have parityStep :
      StateTransition.EvalsToInTime
        machine.step
        (cfg .parity state
          [] [] aligned [] [] [])
        (some
          (cfg .dropAligned
            (storeSecond state none)
            [] [] aligned [] [] []))
        1 :=
    evalsToInTime_one machine.step
      (step_parity_nil state [] aligned [] [] [])
  have drop :=
    dropAligned_evalsInTime
      (storeSecond state none)
      aligned [] [] []
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step 1 (aligned.length + 1)
      (cfg .parity state
        [] [] aligned [] [] [])
      (cfg .dropAligned
        (storeSecond state none)
        [] [] aligned [] [] [])
      (some
        (cfg .copyRestore
          (storeFirst
            (storeSecond state none) none)
          [] [] [] [] [] []))
      parityStep drop
  have restored :=
    copyRestore_evalsInTime
      (storeFirst
        (storeSecond state none) none)
      [] []
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (1 + (aligned.length + 1)) 1
      (cfg .parity state
        [] [] aligned [] [] [])
      (cfg .copyRestore
        (storeFirst
          (storeSecond state none) none)
        [] [] [] [] [] [])
      (some (Turing.haltList machine []))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstTwo)
      (by simpa using restored)
  convert complete using 1 <;> omega

/-- Exact unchanged copy branch for a word beginning in zero. -/
def evenBranch_evalsInTime
    (state : State)
    (aligned remaining : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .parity state
        (false :: remaining) [] aligned [] [] [])
      (some
        (Turing.haltList machine
          (false :: remaining)))
      (aligned.length +
        2 * (false :: remaining).length + 3) := by
  have parityStep :
      StateTransition.EvalsToInTime
        machine.step
        (cfg .parity state
          (false :: remaining) [] aligned [] [] [])
        (some
          (cfg .copyInput
            (storeSecond state (some false))
            remaining [] aligned [] [false] []))
        1 :=
    evalsToInTime_one machine.step
      (step_parity_false state remaining
        [] aligned [] [] [])
  have copied :=
    copyInput_evalsInTime
      (storeSecond state (some false))
      remaining aligned [] [false] []
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step 1 (remaining.length + 1)
      (cfg .parity state
        (false :: remaining) [] aligned [] [] [])
      (cfg .copyInput
        (storeSecond state (some false))
        remaining [] aligned [] [false] [])
      (some
        (cfg .dropAligned
          (storeSecond
            (storeSecond state (some false)) none)
          [] [] aligned []
          (remaining.reverse ++ [false]) []))
      parityStep copied
  have dropped :=
    dropAligned_evalsInTime
      (storeSecond
        (storeSecond state (some false)) none)
      aligned []
      (remaining.reverse ++ [false]) []
  have firstThree :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (1 + (remaining.length + 1))
      (aligned.length + 1)
      (cfg .parity state
        (false :: remaining) [] aligned [] [] [])
      (cfg .dropAligned
        (storeSecond
          (storeSecond state (some false)) none)
        [] [] aligned []
        (remaining.reverse ++ [false]) [])
      (some
        (cfg .copyRestore
          (storeFirst
            (storeSecond
              (storeSecond state (some false)) none)
            none)
          [] [] [] []
          (remaining.reverse ++ [false]) []))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstTwo)
      dropped
  have restored :=
    copyRestore_evalsInTime
      (storeFirst
        (storeSecond
          (storeSecond state (some false)) none)
        none)
      (remaining.reverse ++ [false]) []
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (1 + (remaining.length + 1) +
        (aligned.length + 1))
      ((remaining.reverse ++ [false]).length + 1)
      (cfg .parity state
        (false :: remaining) [] aligned [] [] [])
      (cfg .copyRestore
        (storeFirst
          (storeSecond
            (storeSecond state (some false)) none)
          none)
        [] [] [] []
        (remaining.reverse ++ [false]) [])
      (some
        (Turing.haltList machine
          ((remaining.reverse ++ [false]).reverse ++ [])))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstThree)
      restored
  convert complete using 1 <;>
    simp [List.reverse_append] <;>
    omega

/-- Exact odd-tag branch: consume the tag, guarded-reflect its tail, then
restore the tag. -/
def oddBranch_evalsInTime
    (state : State)
    (first boundary : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .parity state
        (true :: boundary) [] first [] [] [])
      (some
        (Turing.haltList machine
          (finishOddWord
            (binaryBorrowOut true first boundary)
            (binaryDifferenceBits true first boundary)
            boundary)))
      (1 + buildTime first boundary +
        (binaryDifferenceBits true first boundary).length +
        boundary.length + 4) := by
  have parityStep :
      StateTransition.EvalsToInTime
        machine.step
        (cfg .parity state
          (true :: boundary) [] first [] [] [])
        (some
          (cfg .columnFirst (columnState true)
            boundary [] first [] [] []))
        1 :=
    evalsToInTime_one machine.step
      (step_parity_true state boundary
        [] first [] [] [])
  have build :=
    build_evalsInTime true first boundary [] [] []
  let digits := binaryDifferenceBits true first boundary
  let finalBorrow := binaryBorrowOut true first boundary
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step 1 (buildTime first boundary)
      (cfg .parity state
        (true :: boundary) [] first [] [] [])
      (cfg .columnFirst (columnState true)
        boundary [] first [] [] [])
      (some
        (cfg .columnFirst
          (columnState finalBorrow)
          [] [] [] (digits.reverse ++ [])
          (boundary.reverse ++ []) []))
      parityStep
      (by simpa [digits, finalBorrow] using build)
  have finish :=
    finishOdd_evalsInTime
      finalBorrow digits boundary []
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (1 + buildTime first boundary)
      (digits.length + boundary.length + 4)
      (cfg .parity state
        (true :: boundary) [] first [] [] [])
      (cfg .columnFirst (columnState finalBorrow)
        [] [] [] digits.reverse boundary.reverse [])
      (some
        (Turing.haltList machine
          (finishOddWord finalBorrow digits boundary ++ [])))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstTwo)
      finish
  convert complete using 1 <;>
    simp [digits, finalBorrow,
      Nat.add_comm, Nat.add_left_comm,
      Nat.add_assoc]

/-! ## Complete exact run and standard endpoint -/

/-- Semantic attachment transformation on arbitrary little-endian words. -/
def attachmentReflectionWords
    (words : List Bool × List Bool) : List Bool :=
  match words.2 with
  | [] => []
  | false :: remaining => false :: remaining
  | true :: boundary =>
      finishOddWord
        (binaryBorrowOut true words.1 boundary)
        (binaryDifferenceBits true words.1 boundary)
        boundary

/-- Exact post-preparation running time selected by the attachment tag. -/
def branchTime
    (first entry : List Bool) : ℕ :=
  match entry with
  | [] => first.length + 3
  | false :: remaining =>
      first.length +
        2 * (false :: remaining).length + 3
  | true :: boundary =>
      1 + buildTime first boundary +
        (binaryDifferenceBits true first boundary).length +
        boundary.length + 4

/-- Total exact running time including product parsing and alignment. -/
def attachmentTime
    (first entry : List Bool) : ℕ :=
  3 * first.length + 2 +
    branchTime first entry

/-- Complete exact run under Undec.Core.Holant's self-delimiting raw-word product
encoding. -/
def attachmentReflectionWords_evalsInTime
    (first entry : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (Turing.initList machine
        ((prodBitEncoding
            bitstringEncoding bitstringEncoding).encode
          (first, entry)))
      (some
        (Turing.haltList machine
          (bitstringEncoding.encode
            (attachmentReflectionWords (first, entry)))))
      (attachmentTime first entry) := by
  rw [initList_eq_cfg]
  have preparation :=
    prepare_evalsInTime first entry [] [] []
  cases entry with
  | nil =>
      have branch :=
        zeroBranch_evalsInTime
          (columnState true) first
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step
          (3 * first.length + 2)
          (first.length + 3)
          (cfg .firstToken (columnState true)
            (productFirstFrame first ++ [])
            [] [] [] [] [])
          (cfg .parity (columnState true)
            [] [] first [] [] [])
          (some (Turing.haltList machine []))
          preparation branch
      simpa [prodBitEncoding_encode,
        bitstringEncoding_encode,
        attachmentReflectionWords,
        attachmentTime, branchTime,
        Nat.add_comm, Nat.add_left_comm,
        Nat.add_assoc] using complete
  | cons tag remaining =>
      cases tag with
      | false =>
          have branch :=
            evenBranch_evalsInTime
              (columnState true) first remaining
          have complete :=
            StateTransition.EvalsToInTime.trans
              machine.step
              (3 * first.length + 2)
              (first.length +
                2 * (false :: remaining).length + 3)
              (cfg .firstToken (columnState true)
                (productFirstFrame first ++
                  false :: remaining)
                [] [] [] [] [])
              (cfg .parity (columnState true)
                (false :: remaining) [] first [] [] [])
              (some
                (Turing.haltList machine
                  (false :: remaining)))
              preparation branch
          simpa [prodBitEncoding_encode,
            bitstringEncoding_encode,
            attachmentReflectionWords,
            attachmentTime, branchTime,
            Nat.add_comm, Nat.add_left_comm,
            Nat.add_assoc] using complete
      | true =>
          have branch :=
            oddBranch_evalsInTime
              (columnState true) first remaining
          have complete :=
            StateTransition.EvalsToInTime.trans
              machine.step
              (3 * first.length + 2)
              (1 + buildTime first remaining +
                (binaryDifferenceBits
                    true first remaining).length +
                remaining.length + 4)
              (cfg .firstToken (columnState true)
                (productFirstFrame first ++
                  true :: remaining)
                [] [] [] [] [])
              (cfg .parity (columnState true)
                (true :: remaining) [] first [] [] [])
              (some
                (Turing.haltList machine
                  (finishOddWord
                    (binaryBorrowOut true first remaining)
                    (binaryDifferenceBits true first remaining)
                    remaining)))
              preparation branch
          simpa [prodBitEncoding_encode,
            bitstringEncoding_encode,
            attachmentReflectionWords,
            attachmentTime, branchTime,
            Nat.add_comm, Nat.add_left_comm,
            Nat.add_assoc] using complete

theorem buildTime_eq_two_mul_length
    (borrow : Bool)
    (first second : List Bool) :
    buildTime first second =
      2 *
        (binaryDifferenceBits borrow first second).length :=
  TM2BinarySubtraction.buildTime_eq_two_mul_length
    borrow first second

/-- Every branch fits `4X+1` in self-delimiting encoded input length. -/
theorem attachmentTime_le
    (first entry : List Bool) :
    attachmentTime first entry ≤
      4 *
          (prodBitEncoding
              bitstringEncoding bitstringEncoding).size
            (first, entry) +
        1 := by
  cases entry with
  | nil =>
      simp [attachmentTime, branchTime,
        prodBitEncoding_size,
        bitstringEncoding_size]
      omega
  | cons tag remaining =>
      cases tag with
      | false =>
          simp [attachmentTime, branchTime,
            prodBitEncoding_size,
            bitstringEncoding_size]
          omega
      | true =>
          have build :=
            buildTime_eq_two_mul_length
              true first remaining
          have digits :=
            binaryDifferenceBits_length_le
              true first remaining
          simp only [attachmentTime, branchTime,
            prodBitEncoding_size,
            bitstringEncoding_size,
            List.length_cons]
          omega

/-- Raw attachment reflection output is no longer than its encoded pair
input. -/
theorem attachmentReflectionWords_size_le
    (words : List Bool × List Bool) :
    bitstringEncoding.size
        (attachmentReflectionWords words) ≤
      (prodBitEncoding
        bitstringEncoding bitstringEncoding).size words := by
  rcases words with ⟨first, entry⟩
  cases entry with
  | nil =>
      simp [attachmentReflectionWords]
  | cons tag remaining =>
      cases tag with
      | false =>
          simp [attachmentReflectionWords,
            prodBitEncoding_size,
            bitstringEncoding_size]
      | true =>
          by_cases hborrow :
              binaryBorrowOut true first remaining = true
          · simp [attachmentReflectionWords,
              finishOddWord, hborrow,
              prodBitEncoding_size,
              bitstringEncoding_size]
          · have hfalse :
                binaryBorrowOut true first remaining = false := by
              cases h : binaryBorrowOut true first remaining
              · rfl
              · exact (hborrow h).elim
            have digits :=
              binaryDifferenceBits_length_le
                true first remaining
            have canonical :=
              canonicalLittleEndian_length_le
                (binaryDifferenceBits true first remaining)
            simp only [attachmentReflectionWords,
              finishOddWord, hfalse,
              Bool.false_eq_true, ↓reduceIte,
              prodBitEncoding_size,
              bitstringEncoding_size,
              List.length_cons]
            omega

/-- Raw attachment reflection has polynomial output size. -/
theorem attachmentReflectionWords_polynomialOutputSize :
    PolynomialOutputSize
      (prodBitEncoding
        bitstringEncoding bitstringEncoding)
      bitstringEncoding
      attachmentReflectionWords := by
  refine ⟨1, 1, ?_⟩
  intro words
  have bound :=
    attachmentReflectionWords_size_le words
  simpa using bound.trans
    (Nat.le_add_right
      ((prodBitEncoding
        bitstringEncoding bitstringEncoding).size words)
      1)

/-- Explicit standard-machine witness for raw attachment reflection. -/
noncomputable def attachmentReflectionWordsPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      (prodBitEncoding
        bitstringEncoding bitstringEncoding).encode
      bitstringEncoding.encode
      attachmentReflectionWords where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 4 * Polynomial.X + 1
  outputsFun words := by
    rcases words with ⟨first, entry⟩
    unfold Turing.TM2OutputsInTime
    have run :=
      EvalsToInTime.mono
        (secondBound :=
          Polynomial.eval
            ((prodBitEncoding
                bitstringEncoding bitstringEncoding).encode
              (first, entry)).length
            (4 * Polynomial.X + 1))
        (attachmentReflectionWords_evalsInTime first entry)
        (by
          simp only [Polynomial.eval_add,
            Polynomial.eval_mul,
            Polynomial.eval_ofNat,
            Polynomial.eval_X]
          simpa [BitEncoding.size] using
            attachmentTime_le first entry)
    convert run using 1 <;> simp

/-- Raw encoded-attachment reflection reaches Undec.Core.Holant's standard
polynomial-time endpoint. -/
theorem attachmentReflectionWords_polytime :
    PolytimeComputable
      (prodBitEncoding
        bitstringEncoding bitstringEncoding)
      bitstringEncoding
      attachmentReflectionWords :=
  ⟨attachmentReflectionWordsPolytimeWitness⟩

end Undec.Core.Holant.Complexity.TM2BinaryAttachmentReflection
