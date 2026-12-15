module

public import Undec.Core.Holant.Complexity.TM2.BinaryComparison

/-!
# Binary-addition machine definition

This module specialises the shared binary-product parser to addition and
exposes the complete stack invariant and local transition equations.  Input
words are little-endian and use Undec.Core.Holant's self-delimiting product encoding.
The finite control carries the incoming or live addition carry.

Recursive preparation, carry-scan, finishing, complexity, and canonical
natural-number theorems are proved in separate modules.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryAddition

open Turing
open Undec.Core.Holant.Complexity.TM2BinaryComparison

/-- Shared binary-product machine in addition mode. -/
abbrev machine
    (incomingCarry : Bool) : Turing.FinTM2 :=
  machineFor (.add incomingCarry)

/-- Complete stack invariant for addition mode. -/
def additionStacks
    (incomingCarry : Bool)
    (input reverse aligned sum output : List Bool) :
    ∀ stack : Stack,
      List ((machine incomingCarry).Γ stack)
  | .input => input
  | .reverse => reverse
  | .aligned => aligned
  | .difference => sum
  | .preserved => []
  | .output => output

@[simp]
theorem additionStacks_update_input
    (incomingCarry : Bool)
    (input replacement reverse aligned sum output :
      List Bool) :
    Function.update
        (additionStacks incomingCarry
          input reverse aligned sum output)
        .input replacement =
      additionStacks incomingCarry
        replacement reverse aligned sum output := by
  funext stack
  cases stack <;> simp [additionStacks]

@[simp]
theorem additionStacks_update_reverse
    (incomingCarry : Bool)
    (input reverse replacement aligned sum output :
      List Bool) :
    Function.update
        (additionStacks incomingCarry
          input reverse aligned sum output)
        .reverse replacement =
      additionStacks incomingCarry
        input replacement aligned sum output := by
  funext stack
  cases stack <;> simp [additionStacks]

@[simp]
theorem additionStacks_update_aligned
    (incomingCarry : Bool)
    (input reverse aligned replacement sum output :
      List Bool) :
    Function.update
        (additionStacks incomingCarry
          input reverse aligned sum output)
        .aligned replacement =
      additionStacks incomingCarry
        input reverse replacement sum output := by
  funext stack
  cases stack <;> simp [additionStacks]

@[simp]
theorem additionStacks_update_sum
    (incomingCarry : Bool)
    (input reverse aligned sum replacement output :
      List Bool) :
    Function.update
        (additionStacks incomingCarry
          input reverse aligned sum output)
        .difference replacement =
      additionStacks incomingCarry
        input reverse aligned replacement output := by
  funext stack
  cases stack <;> simp [additionStacks]

@[simp]
theorem additionStacks_update_output
    (incomingCarry : Bool)
    (input reverse aligned sum output replacement :
      List Bool) :
    Function.update
        (additionStacks incomingCarry
          input reverse aligned sum output)
        .output replacement =
      additionStacks incomingCarry
        input reverse aligned sum replacement := by
  funext stack
  cases stack <;> simp [additionStacks]

/-- Addition configuration exposing every work stack. -/
def cfg
    (incomingCarry : Bool)
    (label : Label)
    (state : State)
    (input reverse aligned sum output : List Bool) :
    (machine incomingCarry).Cfg where
  l := some label
  var := state
  stk :=
    additionStacks incomingCarry
      input reverse aligned sum output

/-- Standard initial addition configuration. -/
theorem initList_eq_cfg
    (incomingCarry : Bool)
    (word : List Bool) :
    Turing.initList (machine incomingCarry) word =
      cfg incomingCarry .firstToken
        (columnState incomingCarry)
        word [] [] [] [] := by
  unfold Turing.initList cfg additionStacks
    machine machineFor Operation.initialBorrow
  congr 1
  funext stack
  cases stack <;> rfl

/-! ## Local parser and alignment transitions -/

/-- A leading zero starts one framed first-component payload token. -/
theorem step_firstToken_payload
    (incomingCarry : Bool)
    (state : State)
    (bit : Bool)
    (remaining reverse aligned sum output :
      List Bool) :
    (machine incomingCarry).step
        (cfg incomingCarry .firstToken state
          (false :: bit :: remaining)
          reverse aligned sum output) =
      some
        (cfg incomingCarry .firstPayload
          (storeFirst state (some false))
          (bit :: remaining)
          reverse aligned sum output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, additionStacks,
    storeFirst]
  rfl

/-- The payload bit is pushed onto first-component reversal storage. -/
theorem step_firstPayload
    (incomingCarry : Bool)
    (state : State)
    (bit : Bool)
    (remaining reverse aligned sum output :
      List Bool) :
    (machine incomingCarry).step
        (cfg incomingCarry .firstPayload state
          (bit :: remaining)
          reverse aligned sum output) =
      some
        (cfg incomingCarry .firstToken
          (storeFirst state (some bit))
          remaining (bit :: reverse)
          aligned sum output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, additionStacks,
    storeFirst]
  rfl

/-- The product delimiter starts order-restoring alignment. -/
theorem step_firstToken_delimiter
    (incomingCarry : Bool)
    (state : State)
    (remaining reverse aligned sum output :
      List Bool) :
    (machine incomingCarry).step
        (cfg incomingCarry .firstToken state
          (true :: remaining)
          reverse aligned sum output) =
      some
        (cfg incomingCarry .align
          (storeFirst state (some true))
          remaining reverse aligned sum output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, additionStacks,
    storeFirst]
  rfl

/-- One alignment transition moves a reversed first-component bit. -/
theorem step_align_cons
    (incomingCarry : Bool)
    (state : State)
    (bit : Bool)
    (remaining input aligned sum output :
      List Bool) :
    (machine incomingCarry).step
        (cfg incomingCarry .align state input
          (bit :: remaining) aligned sum output) =
      some
        (cfg incomingCarry .align
          (storeFirst state (some bit))
          input remaining (bit :: aligned)
          sum output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, additionStacks,
    storeFirst]
  rfl

/-- Empty reversal storage enters the first addition column. -/
theorem step_align_nil
    (incomingCarry : Bool)
    (state : State)
    (input aligned sum output : List Bool) :
    (machine incomingCarry).step
        (cfg incomingCarry .align state input
          [] aligned sum output) =
      some
        (cfg incomingCarry .columnFirst
          (storeFirst state none)
          input [] aligned sum output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, additionStacks,
    storeFirst]
  rfl

/-! ## Local carry-scan transitions -/

/-- Pop a present first-word bit before inspecting the second word. -/
theorem step_columnFirst_cons
    (incomingCarry carry first : Bool)
    (firsts second reverse sum output :
      List Bool) :
    (machine incomingCarry).step
        (cfg incomingCarry .columnFirst
          (columnState carry)
          second reverse (first :: firsts)
          sum output) =
      some
        (cfg incomingCarry .columnSecond
          { borrow := carry
            first := some first
            second := none }
          second reverse firsts sum output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, additionStacks,
    columnState, storeFirst]
  rfl

/-- Record exhaustion of the first word before inspecting the second. -/
theorem step_columnFirst_nil
    (incomingCarry carry : Bool)
    (second reverse sum output : List Bool) :
    (machine incomingCarry).step
        (cfg incomingCarry .columnFirst
          (columnState carry)
          second reverse [] sum output) =
      some
        (cfg incomingCarry .columnSecond
          { borrow := carry
            first := none
            second := none }
          second reverse [] sum output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, additionStacks,
    columnState, storeFirst]
  rfl

/-- A column with only a first-word bit advances using zero padding. -/
theorem step_columnSecond_firstOnly
    (incomingCarry carry first : Bool)
    (firsts reverse sum output : List Bool) :
    (machine incomingCarry).step
        (cfg incomingCarry .columnSecond
          { borrow := carry
            first := some first
            second := none }
          [] reverse firsts sum output) =
      some
        (cfg incomingCarry .columnFirst
          (columnState
            (binaryCarryStep carry first false))
          [] reverse firsts
          (binarySumBit carry first false :: sum)
          output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, additionStacks,
    storeSecond, advanceCarry, columnState]
  rfl

/-- A column with only a second-word bit advances using zero padding. -/
theorem step_columnSecond_secondOnly
    (incomingCarry carry second : Bool)
    (seconds reverse sum output : List Bool) :
    (machine incomingCarry).step
        (cfg incomingCarry .columnSecond
          { borrow := carry
            first := none
            second := none }
          (second :: seconds) reverse [] sum output) =
      some
        (cfg incomingCarry .columnFirst
          (columnState
            (binaryCarryStep carry false second))
          seconds reverse []
          (binarySumBit carry false second :: sum)
          output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, additionStacks,
    storeSecond, advanceCarry, columnState]
  rfl

/-- A column with two present bits advances with their ordinary carry step. -/
theorem step_columnSecond_both
    (incomingCarry carry first second : Bool)
    (firsts seconds reverse sum output :
      List Bool) :
    (machine incomingCarry).step
        (cfg incomingCarry .columnSecond
          { borrow := carry
            first := some first
            second := none }
          (second :: seconds) reverse firsts
          sum output) =
      some
        (cfg incomingCarry .columnFirst
          (columnState
            (binaryCarryStep carry first second))
          seconds reverse firsts
          (binarySumBit carry first second :: sum)
          output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, additionStacks,
    storeSecond, advanceCarry, columnState]
  rfl

/-- Exhausted columns without a final carry route to canonical high-zero
trimming. -/
theorem step_columnSecond_finish_noCarry
    (incomingCarry : Bool)
    (sum output : List Bool) :
    (machine incomingCarry).step
        (cfg incomingCarry .columnSecond
          { borrow := false
            first := none
            second := none }
          [] [] [] sum output) =
      some
        (cfg incomingCarry .trim
          { borrow := false
            first := none
            second := none }
          [] [] [] sum output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, additionStacks]
  rfl

/-- Exhausted columns with a final carry prepend the active
most-significant digit and route directly to emission. -/
theorem step_columnSecond_finish_carry
    (incomingCarry : Bool)
    (sum output : List Bool) :
    (machine incomingCarry).step
        (cfg incomingCarry .columnSecond
          { borrow := true
            first := none
            second := none }
          [] [] [] sum output) =
      some
        (cfg incomingCarry .emit
          { borrow := true
            first := none
            second := none }
          [] [] [] (true :: sum) output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, additionStacks]
  rfl

/-! ## Local trim and emit transitions -/

/-- A high zero is discarded during canonicalisation. -/
theorem step_trim_false
    (incomingCarry : Bool)
    (state : State)
    (stored output : List Bool) :
    (machine incomingCarry).step
        (cfg incomingCarry .trim state
          [] [] [] (false :: stored) output) =
      some
        (cfg incomingCarry .trim
          (storeFirst state (some false))
          [] [] [] stored output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, additionStacks,
    storeFirst]
  rfl

/-- The first active high bit begins ordinary emission. -/
theorem step_trim_true
    (incomingCarry : Bool)
    (state : State)
    (stored output : List Bool) :
    (machine incomingCarry).step
        (cfg incomingCarry .trim state
          [] [] [] (true :: stored) output) =
      some
        (cfg incomingCarry .emit
          (storeFirst state (some true))
          [] [] [] stored (true :: output)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, additionStacks,
    storeFirst]
  rfl

/-- Exhausting only high zeros halts with the existing output. -/
theorem step_trim_nil
    (incomingCarry : Bool)
    (state : State)
    (output : List Bool) :
    (machine incomingCarry).step
        (cfg incomingCarry .trim state
          [] [] [] [] output) =
      some
        (Turing.haltList
          (machine incomingCarry) output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    Turing.haltList, machine, machineFor,
    cfg, additionStacks, storeFirst,
    Operation.initialBorrow]
  congr 2
  funext stack
  cases stack <;> rfl

/-- Emit one stored sum bit while restoring little-endian order. -/
theorem step_emit_cons
    (incomingCarry : Bool)
    (state : State)
    (bit : Bool)
    (stored output : List Bool) :
    (machine incomingCarry).step
        (cfg incomingCarry .emit state
          [] [] [] (bit :: stored) output) =
      some
        (cfg incomingCarry .emit
          (storeFirst state (some bit))
          [] [] [] stored (bit :: output)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, additionStacks,
    storeFirst]
  rfl

/-- Empty sum storage halts with the restored output. -/
theorem step_emit_nil
    (incomingCarry : Bool)
    (state : State)
    (output : List Bool) :
    (machine incomingCarry).step
        (cfg incomingCarry .emit state
          [] [] [] [] output) =
      some
        (Turing.haltList
          (machine incomingCarry) output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    Turing.haltList, machine, machineFor,
    cfg, additionStacks, storeFirst,
    Operation.initialBorrow]
  congr 2
  funext stack
  cases stack <;> rfl

end Undec.Core.Holant.Complexity.TM2BinaryAddition
