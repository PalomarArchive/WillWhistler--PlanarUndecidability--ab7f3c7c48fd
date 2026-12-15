module

public import Undec.Core.Holant.Complexity.BitModel
public import Undec.Core.Holant.Complexity.SizeRelation
public import Undec.Core.Holant.Complexity.TM2.Run
public import Undec.Core.Holant.Encoding.NaturalAddition
public import Undec.Core.Holant.Encoding.Product

/-!
# Strict comparison of little-endian binary words

This module gives a finite multi-stack TM2 for strict comparison of two
arbitrary little-endian Boolean words.  Its input uses Undec.Core.Holant's public product
encoding: the first word is self-delimited, while the second occupies the
remaining input.

The machine performs three visibly separate phases:

1. parse the framed first component onto a reversing stack;
2. restore that component's little-endian order on an aligned stack;
3. scan both words from least to most significant bit while carrying the
   subtraction borrow in finite control.

The final borrow is the one-bit answer.  The proof below exposes every local
transition, the exact recursive run, a linear input-length bound, and the
standard `PolytimeComputable` endpoint.  Canonical natural-number comparison
is a separate client of this representation-level primitive.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryComparison

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- Input, first-word reversal, aligned first word, and one-bit output. -/
inductive Stack
  | input
  | reverse
  | aligned
  | difference
  | preserved
  | output
  deriving DecidableEq

instance : Fintype Stack where
  elems :=
    {.input, .reverse, .aligned,
      .difference, .preserved, .output}
  complete stack := by
    cases stack <;> simp

/-- Parsing, alignment, and column-scan phases. -/
inductive Label
  | firstToken
  | firstPayload
  | align
  | parity
  | copyInput
  | dropAligned
  | copyRestore
  | columnFirst
  | columnSecond
  | discard
  | dropPreserved
  | trim
  | emit
  | restore
  | reversePreserved
  | decrement
  | copyRemainder
  | discardPreserved
  | trimPreserved
  | emitPreserved
  deriving DecidableEq

instance : Fintype Label where
  elems :=
    {.firstToken, .firstPayload, .align,
      .parity, .copyInput, .copyRestore,
      .dropAligned,
      .columnFirst, .columnSecond,
      .discard, .dropPreserved, .trim, .emit,
      .restore, .reversePreserved, .decrement,
      .copyRemainder, .discardPreserved,
      .trimPreserved, .emitPreserved}
  complete label := by
    cases label <;> simp

/-- Finite control: the live borrow and the two most recently popped bits. -/
structure State where
  borrow : Bool
  first : Option Bool
  second : Option Bool
  deriving DecidableEq, Fintype

/-- Record a bit popped from the first-component or alignment stack. -/
def storeFirst
    (state : State) (value : Option Bool) : State :=
  {state with first := value}

/-- Record a bit popped from the second-component input. -/
def storeSecond
    (state : State) (value : Option Bool) : State :=
  {state with second := value}

/-- Advance one padded subtraction column and clear both bit buffers. -/
def advanceBorrow
    (state : State) : State where
  borrow :=
    binaryBorrowStep state.borrow
      (state.first.getD false)
      (state.second.getD false)
  first := none
  second := none

/-- Advance one padded addition column and clear both bit buffers. -/
def advanceCarry
    (state : State) : State where
  borrow :=
    binaryCarryStep state.borrow
      (state.first.getD false)
      (state.second.getD false)
  first := none
  second := none

/-- Canonical control state at the start of a subtraction column. -/
def columnState (borrow : Bool) : State where
  borrow := borrow
  first := none
  second := none

/-- Output mode of the shared binary-product machine. -/
inductive Operation
  | compare
  | subtract (incomingBorrow : Bool)
  | add (incomingCarry : Bool)
  | guardedReflect
  | reflectAttachment
  | compressOne
  deriving DecidableEq, Fintype

/-- Initial borrow selected by the operation mode. -/
def Operation.initialBorrow : Operation → Bool
  | .compare => false
  | .subtract incomingBorrow => incomingBorrow
  | .add incomingCarry => incomingCarry
  | .guardedReflect => true
  | .reflectAttachment => true
  | .compressOne => false

/-- Parse and align two little-endian words, then either emit their final
borrow or their canonical truncated difference. -/
abbrev machineFor
    (operation : Operation) : Turing.FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := Label
  main := .firstToken
  σ := State
  initialState := columnState operation.initialBorrow
  m
    | .firstToken =>
        .pop .input storeFirst
          (.branch (fun state => state.first.isSome)
            (.branch
              (fun state => state.first.getD false)
              (.goto fun _ => .align)
              (.goto fun _ => .firstPayload))
            .halt)
    | .firstPayload =>
        .pop .input storeFirst
          (.branch (fun state => state.first.isSome)
            (.push .reverse
              (fun state => state.first.getD false)
              (.goto fun _ => .firstToken))
            .halt)
    | .align =>
        .pop .reverse storeFirst
          (.branch (fun state => state.first.isSome)
            (.push .aligned
              (fun state => state.first.getD false)
              (.goto fun _ => .align))
            (match operation with
            | .reflectAttachment =>
                .goto fun _ => .parity
            | _ =>
                .goto fun _ => .columnFirst))
    | .parity =>
        .pop .input storeSecond
          (.branch (fun state => state.second.isSome)
            (.branch
              (fun state => state.second.getD false)
              (.load
                (fun _ =>
                  columnState operation.initialBorrow)
                (.goto fun _ => .columnFirst))
              (.push .preserved
                (fun state => state.second.getD false)
                (.goto fun _ => .copyInput)))
            (.goto fun _ => .dropAligned))
    | .copyInput =>
        .pop .input storeSecond
          (.branch (fun state => state.second.isSome)
            (.push .preserved
              (fun state => state.second.getD false)
              (.goto fun _ => .copyInput))
            (.goto fun _ => .dropAligned))
    | .dropAligned =>
        .pop .aligned storeFirst
          (.branch (fun state => state.first.isSome)
            (.goto fun _ => .dropAligned)
            (.goto fun _ => .copyRestore))
    | .copyRestore =>
        .pop .preserved storeFirst
          (.branch (fun state => state.first.isSome)
            (.push .output
              (fun state => state.first.getD false)
              (.goto fun _ => .copyRestore))
            (.load
              (fun _ =>
                columnState operation.initialBorrow)
              .halt))
    | .columnFirst =>
        .pop .aligned storeFirst
          (.goto fun _ => .columnSecond)
    | .columnSecond =>
        .pop .input storeSecond
          (match operation with
          | .compare =>
              .branch
                (fun state =>
                  state.first.isNone &&
                    state.second.isNone)
                (.push .output
                  (fun state => state.borrow)
                  (.load
                    (fun _ =>
                      columnState
                        operation.initialBorrow)
                    .halt))
                (.load advanceBorrow
                  (.goto fun _ => .columnFirst))
          | .subtract _ =>
              .branch
                (fun state =>
                  state.first.isNone &&
                    state.second.isNone)
                (.branch
                  (fun state => state.borrow)
                  (.goto fun _ => .discard)
                  (.goto fun _ => .trim))
                (.push .difference
                  (fun state =>
                    binaryDifferenceBit
                      state.borrow
                      (state.first.getD false)
                      (state.second.getD false))
                  (.load advanceBorrow
                    (.goto fun _ => .columnFirst)))
          | .add _ =>
              .branch
                (fun state =>
                  state.first.isNone &&
                    state.second.isNone)
                (.branch
                  (fun state => state.borrow)
                  (.push .difference (fun _ => true)
                    (.goto fun _ => .emit))
                  (.goto fun _ => .trim))
                (.push .difference
                  (fun state =>
                    binarySumBit
                      state.borrow
                      (state.first.getD false)
                      (state.second.getD false))
                  (.load advanceCarry
                    (.goto fun _ => .columnFirst)))
          | .guardedReflect =>
              .branch
                (fun state =>
                  state.first.isNone &&
                    state.second.isNone)
                (.branch
                  (fun state => state.borrow)
                  (.goto fun _ => .discard)
                  (.goto fun _ => .dropPreserved))
                (.branch
                  (fun state => state.second.isSome)
                  (.push .preserved
                    (fun state =>
                      state.second.getD false)
                    (.push .difference
                      (fun state =>
                        binaryDifferenceBit
                          state.borrow
                          (state.first.getD false)
                          (state.second.getD false))
                      (.load advanceBorrow
                        (.goto fun _ => .columnFirst))))
                  (.push .difference
                    (fun state =>
                      binaryDifferenceBit
                        state.borrow
                        (state.first.getD false)
                        (state.second.getD false))
                    (.load advanceBorrow
                      (.goto fun _ => .columnFirst))))
          | .reflectAttachment =>
              .branch
                (fun state =>
                  state.first.isNone &&
                    state.second.isNone)
                (.branch
                  (fun state => state.borrow)
                  (.goto fun _ => .discard)
                  (.goto fun _ => .dropPreserved))
                (.branch
                  (fun state => state.second.isSome)
                  (.push .preserved
                    (fun state =>
                      state.second.getD false)
                    (.push .difference
                      (fun state =>
                        binaryDifferenceBit
                          state.borrow
                          (state.first.getD false)
                          (state.second.getD false))
                      (.load advanceBorrow
                        (.goto fun _ => .columnFirst))))
                  (.push .difference
                    (fun state =>
                      binaryDifferenceBit
                        state.borrow
                        (state.first.getD false)
                      (state.second.getD false))
                    (.load advanceBorrow
                      (.goto fun _ => .columnFirst))))
          | .compressOne =>
              .branch
                (fun state =>
                  state.first.isNone &&
                    state.second.isNone)
                (.branch
                  (fun state => state.borrow)
                  (.goto fun _ => .reversePreserved)
                  (.goto fun _ => .trimPreserved))
                (.branch
                  (fun state => state.second.isSome)
                  (.push .preserved
                    (fun state =>
                      state.second.getD false)
                    (.load advanceBorrow
                      (.goto fun _ => .columnFirst)))
                  (.load advanceBorrow
                    (.goto fun _ => .columnFirst))))
    | .discard =>
        .pop .difference storeFirst
          (.branch (fun state => state.first.isSome)
            (.goto fun _ => .discard)
            (match operation with
            | .guardedReflect | .reflectAttachment =>
                .goto fun _ => .restore
            | _ =>
                .load
                  (fun _ =>
                    columnState operation.initialBorrow)
                  .halt))
    | .dropPreserved =>
        .pop .preserved storeFirst
          (.branch (fun state => state.first.isSome)
            (.goto fun _ => .dropPreserved)
            (.goto fun _ => .trim))
    | .trim =>
        .pop .difference storeFirst
          (.branch (fun state => state.first.isSome)
            (.branch
              (fun state => state.first.getD false)
              (.push .output
                (fun state => state.first.getD false)
                (.goto fun _ => .emit))
              (.goto fun _ => .trim))
            (match operation with
            | .reflectAttachment =>
                .push .output (fun _ => true)
                  (.load
                    (fun _ =>
                      columnState operation.initialBorrow)
                    .halt)
            | _ =>
                .load
                  (fun _ =>
                    columnState operation.initialBorrow)
                  .halt))
    | .emit =>
        .pop .difference storeFirst
          (.branch (fun state => state.first.isSome)
            (.push .output
              (fun state => state.first.getD false)
              (.goto fun _ => .emit))
            (match operation with
            | .reflectAttachment =>
                .push .output (fun _ => true)
                  (.load
                    (fun _ =>
                      columnState operation.initialBorrow)
                    .halt)
            | _ =>
                .load
                  (fun _ =>
                    columnState operation.initialBorrow)
                  .halt))
    | .restore =>
        .pop .preserved storeFirst
          (.branch (fun state => state.first.isSome)
            (.push .output
              (fun state => state.first.getD false)
              (.goto fun _ => .restore))
            (match operation with
            | .reflectAttachment =>
                .push .output (fun _ => true)
                  (.load
                    (fun _ =>
                      columnState operation.initialBorrow)
                    .halt)
            | _ =>
                .load
                  (fun _ =>
                    columnState operation.initialBorrow)
                  .halt))
    | .reversePreserved =>
        .pop .preserved storeFirst
          (.branch (fun state => state.first.isSome)
            (.push .difference
              (fun state => state.first.getD false)
              (.goto fun _ => .reversePreserved))
            (.load (fun _ => columnState true)
              (.goto fun _ => .decrement)))
    | .decrement =>
        .pop .difference storeFirst
          (.branch (fun state => state.first.isSome)
            (.branch
              (fun state => state.first.getD false)
              (.push .preserved (fun _ => false)
                (.goto fun _ => .copyRemainder))
              (.push .preserved (fun _ => true)
                (.goto fun _ => .decrement)))
            (.goto fun _ => .discardPreserved))
    | .copyRemainder =>
        .pop .difference storeFirst
          (.branch (fun state => state.first.isSome)
            (.push .preserved
              (fun state => state.first.getD false)
              (.goto fun _ => .copyRemainder))
            (.goto fun _ => .trimPreserved))
    | .discardPreserved =>
        .pop .preserved storeFirst
          (.branch (fun state => state.first.isSome)
            (.goto fun _ => .discardPreserved)
            (.load
              (fun _ =>
                columnState operation.initialBorrow)
              .halt))
    | .trimPreserved =>
        .pop .preserved storeFirst
          (.branch (fun state => state.first.isSome)
            (.branch
              (fun state => state.first.getD false)
              (.push .output
                (fun state => state.first.getD false)
                (.goto fun _ => .emitPreserved))
              (.goto fun _ => .trimPreserved))
            (.load
              (fun _ =>
                columnState operation.initialBorrow)
              .halt))
    | .emitPreserved =>
        .pop .preserved storeFirst
          (.branch (fun state => state.first.isSome)
            (.push .output
              (fun state => state.first.getD false)
              (.goto fun _ => .emitPreserved))
            (.load
              (fun _ =>
                columnState operation.initialBorrow)
              .halt))

/-- Strict-comparison specialisation of the shared binary-product machine. -/
abbrev machine : Turing.FinTM2 :=
  machineFor .compare

/-- Complete four-stack invariant. -/
def comparisonStacks
    (input reverse aligned output : List Bool) :
    ∀ stack : Stack, List (machine.Γ stack)
  | .input => input
  | .reverse => reverse
  | .aligned => aligned
  | .difference => []
  | .preserved => []
  | .output => output

@[simp]
theorem comparisonStacks_update_input
    (input replacement reverse aligned output :
      List Bool) :
    Function.update
        (comparisonStacks input reverse aligned output)
        .input replacement =
      comparisonStacks replacement reverse aligned output := by
  funext stack
  cases stack <;> simp [comparisonStacks]

@[simp]
theorem comparisonStacks_update_reverse
    (input reverse replacement aligned output :
      List Bool) :
    Function.update
        (comparisonStacks input reverse aligned output)
        .reverse replacement =
      comparisonStacks input replacement aligned output := by
  funext stack
  cases stack <;> simp [comparisonStacks]

@[simp]
theorem comparisonStacks_update_aligned
    (input reverse aligned replacement output :
      List Bool) :
    Function.update
        (comparisonStacks input reverse aligned output)
        .aligned replacement =
      comparisonStacks input reverse replacement output := by
  funext stack
  cases stack <;> simp [comparisonStacks]

@[simp]
theorem comparisonStacks_update_output
    (input reverse aligned output replacement :
      List Bool) :
    Function.update
        (comparisonStacks input reverse aligned output)
        .output replacement =
      comparisonStacks input reverse aligned replacement := by
  funext stack
  cases stack <;> simp [comparisonStacks]

/-- A configuration displaying every audit-relevant stack and control field. -/
def cfg
    (label : Label)
    (state : State)
    (input reverse aligned output : List Bool) :
    machine.Cfg where
  l := some label
  var := state
  stk := comparisonStacks input reverse aligned output

/-- The standard initial configuration begins at the first product token
with empty work and output stacks. -/
theorem initList_eq_cfg
    (word : List Bool) :
    Turing.initList machine word =
      cfg .firstToken (columnState false)
        word [] [] [] := by
  unfold Turing.initList cfg comparisonStacks machine
  congr 1
  funext stack
  cases stack <;> rfl

/-! ## Local parsing and alignment transitions -/

/-- A leading zero starts one framed first-component payload token. -/
theorem step_firstToken_payload
    (state : State)
    (bit : Bool)
    (remaining reverse aligned output : List Bool) :
    machine.step
        (cfg .firstToken state
          (false :: bit :: remaining)
          reverse aligned output) =
      some
        (cfg .firstPayload
          (storeFirst state (some false))
          (bit :: remaining)
          reverse aligned output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, comparisonStacks,
    storeFirst]
  rfl

/-- The payload bit is pushed onto the first-component reversing stack. -/
theorem step_firstPayload
    (state : State)
    (bit : Bool)
    (remaining reverse aligned output : List Bool) :
    machine.step
        (cfg .firstPayload state
          (bit :: remaining)
          reverse aligned output) =
      some
        (cfg .firstToken
          (storeFirst state (some bit))
          remaining (bit :: reverse)
          aligned output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, comparisonStacks,
    storeFirst]
  rfl

/-- The product delimiter starts the order-restoring alignment phase. -/
theorem step_firstToken_delimiter
    (state : State)
    (remaining reverse aligned output : List Bool) :
    machine.step
        (cfg .firstToken state
          (true :: remaining)
          reverse aligned output) =
      some
        (cfg .align
          (storeFirst state (some true))
          remaining reverse aligned output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, comparisonStacks,
    storeFirst]
  rfl

/-- One alignment transition moves a reversed first-component bit. -/
theorem step_align_cons
    (state : State)
    (bit : Bool)
    (remaining input aligned output : List Bool) :
    machine.step
        (cfg .align state input
          (bit :: remaining) aligned output) =
      some
        (cfg .align
          (storeFirst state (some bit))
          input remaining (bit :: aligned) output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, comparisonStacks,
    storeFirst]
  rfl

/-- Empty reversal storage enters the first subtraction column. -/
theorem step_align_nil
    (state : State)
    (input aligned output : List Bool) :
    machine.step
        (cfg .align state input [] aligned output) =
      some
        (cfg .columnFirst
          (storeFirst state none)
          input [] aligned output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, comparisonStacks,
    storeFirst]
  rfl

/-! ## Local borrow-scan transitions -/

/-- Pop a present first-word bit before inspecting the second word. -/
theorem step_columnFirst_cons
    (borrow : Bool)
    (first : Bool)
    (firsts second reverse output : List Bool) :
    machine.step
        (cfg .columnFirst (columnState borrow)
          second reverse (first :: firsts) output) =
      some
        (cfg .columnSecond
          { borrow := borrow
            first := some first
            second := none }
          second reverse firsts output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, comparisonStacks,
    columnState, storeFirst]
  rfl

/-- Record exhaustion of the first word before inspecting the second. -/
theorem step_columnFirst_nil
    (borrow : Bool)
    (second reverse output : List Bool) :
    machine.step
        (cfg .columnFirst (columnState borrow)
          second reverse [] output) =
      some
        (cfg .columnSecond
          { borrow := borrow
            first := none
            second := none }
          second reverse [] output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, comparisonStacks,
    columnState, storeFirst]
  rfl

/-- A column with only a first-word bit advances using zero padding on the
second word. -/
theorem step_columnSecond_firstOnly
    (borrow first : Bool)
    (firsts reverse output : List Bool) :
    machine.step
        (cfg .columnSecond
          { borrow := borrow
            first := some first
            second := none }
          [] reverse firsts output) =
      some
        (cfg .columnFirst
          (columnState
            (binaryBorrowStep borrow first false))
          [] reverse firsts output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, comparisonStacks,
    storeSecond, advanceBorrow,
    columnState]
  rfl

/-- A column with only a second-word bit advances using zero padding on the
first word. -/
theorem step_columnSecond_secondOnly
    (borrow second : Bool)
    (seconds reverse output : List Bool) :
    machine.step
        (cfg .columnSecond
          { borrow := borrow
            first := none
            second := none }
          (second :: seconds) reverse [] output) =
      some
        (cfg .columnFirst
          (columnState
            (binaryBorrowStep borrow false second))
          seconds reverse [] output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, comparisonStacks,
    storeSecond, advanceBorrow,
    columnState]
  rfl

/-- A column with two present bits advances with their ordinary borrow step. -/
theorem step_columnSecond_both
    (borrow first second : Bool)
    (firsts seconds reverse output : List Bool) :
    machine.step
        (cfg .columnSecond
          { borrow := borrow
            first := some first
            second := none }
          (second :: seconds) reverse firsts output) =
      some
        (cfg .columnFirst
          (columnState
            (binaryBorrowStep borrow first second))
          seconds reverse firsts output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, comparisonStacks,
    storeSecond, advanceBorrow,
    columnState]
  rfl

/-- Once both padded words are exhausted, emit the final borrow and halt. -/
theorem step_columnSecond_finish
    (borrow : Bool)
    (output : List Bool) :
    machine.step
        (cfg .columnSecond
          { borrow := borrow
            first := none
            second := none }
          [] [] [] output) =
      some
        (Turing.haltList machine
          (borrow :: output)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    Turing.haltList, machine, cfg,
    comparisonStacks, storeSecond,
    columnState]
  congr 2
  funext stack
  cases stack <;> rfl

/-! ## Exact parsing and alignment runs -/

/-- Parsing the first framed word reverses its payload onto private storage.
The product delimiter is consumed, but the unframed second word is not. -/
def scanFirst_evalsInTime
    (state : State)
    (first remaining stored aligned output :
      List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .firstToken state
        (productFirstFrame first ++ remaining)
        stored aligned output)
      (some
        (cfg .align
          (storeFirst state (some true))
          remaining
          (first.reverse ++ stored)
          aligned output))
      (2 * first.length + 1) := by
  induction first generalizing state stored with
  | nil =>
      simpa [productFirstFrame] using
        (evalsToInTime_one machine.step
          (step_firstToken_delimiter state
            remaining stored aligned output))
  | cons bit first induction =>
      have tokenStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .firstToken state
              (productFirstFrame
                  (bit :: first) ++ remaining)
              stored aligned output)
            (some
              (cfg .firstPayload
                (storeFirst state (some false))
                (bit ::
                  (productFirstFrame first ++
                    remaining))
                stored aligned output))
            1 :=
        evalsToInTime_one machine.step
          (by
            simpa [productFirstFrame,
                List.append_assoc] using
              (step_firstToken_payload state bit
                (productFirstFrame first ++ remaining)
                stored aligned output))
      have payloadStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .firstPayload
              (storeFirst state (some false))
              (bit ::
                (productFirstFrame first ++
                  remaining))
              stored aligned output)
            (some
              (cfg .firstToken
                (storeFirst
                  (storeFirst state (some false))
                  (some bit))
                (productFirstFrame first ++
                  remaining)
                (bit :: stored) aligned output))
            1 :=
        evalsToInTime_one machine.step
          (step_firstPayload
            (storeFirst state (some false))
            bit
            (productFirstFrame first ++ remaining)
            stored aligned output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg .firstToken state
            (productFirstFrame
                (bit :: first) ++ remaining)
            stored aligned output)
          (cfg .firstPayload
            (storeFirst state (some false))
            (bit ::
              (productFirstFrame first ++
                remaining))
            stored aligned output)
          (some
            (cfg .firstToken
              (storeFirst
                (storeFirst state (some false))
                (some bit))
              (productFirstFrame first ++ remaining)
              (bit :: stored) aligned output))
          tokenStep payloadStep
      have tailRun :=
        induction
          (storeFirst
            (storeFirst state (some false))
            (some bit))
          (bit :: stored)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 2
          (2 * first.length + 1)
          (cfg .firstToken state
            (productFirstFrame
                (bit :: first) ++ remaining)
            stored aligned output)
          (cfg .firstToken
            (storeFirst
              (storeFirst state (some false))
              (some bit))
            (productFirstFrame first ++ remaining)
            (bit :: stored) aligned output)
          (some
            (cfg .align
              (storeFirst
                (storeFirst
                  (storeFirst state (some false))
                  (some bit))
                (some true))
              remaining
              (first.reverse ++ bit :: stored)
              aligned output))
          (by simpa using firstTwo)
          tailRun
      convert complete using 1 <;>
        simp [storeFirst, List.reverse_cons,
          List.append_assoc] <;> omega

/-- Alignment restores the first word's little-endian order. -/
def align_evalsInTime
    (state : State)
    (input stored aligned output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .align state input stored aligned output)
      (some
        (cfg .columnFirst
          (storeFirst state none)
          input [] (stored.reverse ++ aligned) output))
      (stored.length + 1) := by
  induction stored generalizing state aligned with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_align_nil state input aligned output))
  | cons bit stored induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .align state input
              (bit :: stored) aligned output)
            (some
              (cfg .align
                (storeFirst state (some bit))
                input stored (bit :: aligned) output))
            1 :=
        evalsToInTime_one machine.step
          (step_align_cons state bit stored
            input aligned output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          (cfg .align state input
            (bit :: stored) aligned output)
          (cfg .align
            (storeFirst state (some bit))
            input stored (bit :: aligned) output)
          (some
            (cfg .columnFirst
              (storeFirst
                (storeFirst state (some bit)) none)
              input []
              (stored.reverse ++ bit :: aligned)
              output))
          firstStep
          (induction
            (storeFirst state (some bit))
            (bit :: aligned))
      convert complete using 1 <;>
        simp [storeFirst, List.reverse_cons,
          List.append_assoc]

/-- Parse and align a complete product prefix in exactly `3m+2` steps. -/
def prepare_evalsInTime
    (borrow : Bool)
    (first second output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .firstToken (columnState borrow)
        (productFirstFrame first ++ second)
        [] [] output)
      (some
        (cfg .columnFirst (columnState borrow)
          second [] first output))
      (3 * first.length + 2) := by
  have scan :=
    scanFirst_evalsInTime
      (columnState borrow)
      first second [] [] output
  have align :=
    align_evalsInTime
      (storeFirst
        (columnState borrow) (some true))
      second first.reverse [] output
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (2 * first.length + 1)
      (first.reverse.length + 1)
      (cfg .firstToken (columnState borrow)
        (productFirstFrame first ++ second)
        [] [] output)
      (cfg .align
        (storeFirst
          (columnState borrow) (some true))
        second first.reverse [] output)
      (some
        (cfg .columnFirst
          (storeFirst
            (storeFirst
              (columnState borrow) (some true))
            none)
          second []
          (first.reverse.reverse ++ []) output))
      (by simpa using scan)
      align
  convert complete using 1 <;>
    simp [storeFirst, columnState]
  omega

/-! ## Exact borrow scan -/

/-- Exact recursive cost of the padded column scan, including the final
two empty-stack transitions. -/
def columnTime : List Bool → List Bool → ℕ
  | [], [] => 2
  | _ :: firsts, [] =>
      2 + columnTime firsts []
  | [], _ :: seconds =>
      2 + columnTime [] seconds
  | _ :: firsts, _ :: seconds =>
      2 + columnTime firsts seconds

/-- Scanning two aligned little-endian words emits exactly their final
subtraction borrow. -/
def column_evalsInTime
    (borrow : Bool)
    (first second output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg .columnFirst (columnState borrow)
        second [] first output)
      (some
        (Turing.haltList machine
          (binaryBorrowOut borrow first second ::
            output)))
      (columnTime first second) :=
  match first, second with
  | [], [] => by
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .columnFirst (columnState borrow)
              [] [] [] output)
            (some
              (cfg .columnSecond
                { borrow := borrow
                  first := none
                  second := none }
                [] [] [] output))
            1 :=
        evalsToInTime_one machine.step
          (step_columnFirst_nil borrow [] [] output)
      have secondStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .columnSecond
              { borrow := borrow
                first := none
                second := none }
              [] [] [] output)
            (some
              (Turing.haltList machine
                (borrow :: output)))
            1 :=
        evalsToInTime_one machine.step
          (step_columnSecond_finish borrow output)
      simpa [columnTime, binaryBorrowOut] using
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg .columnFirst (columnState borrow)
            [] [] [] output)
          (cfg .columnSecond
            { borrow := borrow
              first := none
              second := none }
            [] [] [] output)
          (some
            (Turing.haltList machine
              (borrow :: output)))
          firstStep secondStep
  | first :: firsts, [] => by
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .columnFirst (columnState borrow)
              [] [] (first :: firsts) output)
            (some
              (cfg .columnSecond
                { borrow := borrow
                  first := some first
                  second := none }
                [] [] firsts output))
            1 :=
        evalsToInTime_one machine.step
          (step_columnFirst_cons borrow first
            firsts [] [] output)
      have secondStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .columnSecond
              { borrow := borrow
                first := some first
                second := none }
              [] [] firsts output)
            (some
              (cfg .columnFirst
                (columnState
                  (binaryBorrowStep
                    borrow first false))
                [] [] firsts output))
            1 :=
        evalsToInTime_one machine.step
          (step_columnSecond_firstOnly
            borrow first firsts [] output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg .columnFirst (columnState borrow)
            [] [] (first :: firsts) output)
          (cfg .columnSecond
            { borrow := borrow
              first := some first
              second := none }
            [] [] firsts output)
          (some
            (cfg .columnFirst
              (columnState
                (binaryBorrowStep borrow first false))
              [] [] firsts output))
          firstStep secondStep
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 2
          (columnTime firsts [])
          (cfg .columnFirst (columnState borrow)
            [] [] (first :: firsts) output)
          (cfg .columnFirst
            (columnState
              (binaryBorrowStep borrow first false))
            [] [] firsts output)
          (some
            (Turing.haltList machine
              (binaryBorrowOut
                  (binaryBorrowStep borrow first false)
                  firsts [] ::
                output)))
          (by simpa using firstTwo)
          (column_evalsInTime
            (binaryBorrowStep borrow first false)
            firsts [] output)
      simpa [columnTime, binaryBorrowOut,
        Nat.add_comm] using
        complete
  | [], second :: seconds => by
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .columnFirst (columnState borrow)
              (second :: seconds) [] [] output)
            (some
              (cfg .columnSecond
                { borrow := borrow
                  first := none
                  second := none }
                (second :: seconds) [] [] output))
            1 :=
        evalsToInTime_one machine.step
          (step_columnFirst_nil borrow
            (second :: seconds) [] output)
      have secondStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .columnSecond
              { borrow := borrow
                first := none
                second := none }
              (second :: seconds) [] [] output)
            (some
              (cfg .columnFirst
                (columnState
                  (binaryBorrowStep
                    borrow false second))
                seconds [] [] output))
            1 :=
        evalsToInTime_one machine.step
          (step_columnSecond_secondOnly
            borrow second seconds [] output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg .columnFirst (columnState borrow)
            (second :: seconds) [] [] output)
          (cfg .columnSecond
            { borrow := borrow
              first := none
              second := none }
            (second :: seconds) [] [] output)
          (some
            (cfg .columnFirst
              (columnState
                (binaryBorrowStep borrow false second))
              seconds [] [] output))
          firstStep secondStep
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 2
          (columnTime [] seconds)
          (cfg .columnFirst (columnState borrow)
            (second :: seconds) [] [] output)
          (cfg .columnFirst
            (columnState
              (binaryBorrowStep borrow false second))
            seconds [] [] output)
          (some
            (Turing.haltList machine
              (binaryBorrowOut
                  (binaryBorrowStep borrow false second)
                  [] seconds ::
                output)))
          (by simpa using firstTwo)
          (column_evalsInTime
            (binaryBorrowStep borrow false second)
            [] seconds output)
      simpa [columnTime, binaryBorrowOut,
        Nat.add_comm] using
        complete
  | first :: firsts, second :: seconds => by
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .columnFirst (columnState borrow)
              (second :: seconds) []
              (first :: firsts) output)
            (some
              (cfg .columnSecond
                { borrow := borrow
                  first := some first
                  second := none }
                (second :: seconds) []
                firsts output))
            1 :=
        evalsToInTime_one machine.step
          (step_columnFirst_cons borrow first
            firsts (second :: seconds) [] output)
      have secondStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg .columnSecond
              { borrow := borrow
                first := some first
                second := none }
              (second :: seconds) []
              firsts output)
            (some
              (cfg .columnFirst
                (columnState
                  (binaryBorrowStep
                    borrow first second))
                seconds [] firsts output))
            1 :=
        evalsToInTime_one machine.step
          (step_columnSecond_both
            borrow first second
            firsts seconds [] output)
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg .columnFirst (columnState borrow)
            (second :: seconds) []
            (first :: firsts) output)
          (cfg .columnSecond
            { borrow := borrow
              first := some first
              second := none }
            (second :: seconds) []
            firsts output)
          (some
            (cfg .columnFirst
              (columnState
                (binaryBorrowStep
                  borrow first second))
              seconds [] firsts output))
          firstStep secondStep
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 2
          (columnTime firsts seconds)
          (cfg .columnFirst (columnState borrow)
            (second :: seconds) []
            (first :: firsts) output)
          (cfg .columnFirst
            (columnState
              (binaryBorrowStep borrow first second))
            seconds [] firsts output)
          (some
            (Turing.haltList machine
              (binaryBorrowOut
                  (binaryBorrowStep borrow first second)
                  firsts seconds ::
                output)))
          (by simpa using firstTwo)
          (column_evalsInTime
            (binaryBorrowStep borrow first second)
            firsts seconds output)
      simpa [columnTime, binaryBorrowOut,
        Nat.add_comm] using
        complete
termination_by
  first.length + second.length

/-! ## Complete word comparison and standard endpoint -/

/-- Total exact running time of parsing, alignment, and borrow scanning. -/
def comparisonTime
    (first second : List Bool) : ℕ :=
  3 * first.length + 2 +
    columnTime first second

/-- Boolean comparison operation on arbitrary little-endian words. -/
def lessThanWords
    (words : List Bool × List Bool) : Bool :=
  binaryBorrowOut false words.1 words.2

/-- Complete exact run on Undec.Core.Holant's product encoding of two raw words. -/
def lessThanWords_evalsInTime
    (first second : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (Turing.initList machine
        ((prodBitEncoding
            bitstringEncoding bitstringEncoding).encode
          (first, second)))
      (some
        (Turing.haltList machine
          (boolBitEncoding.encode
            (lessThanWords (first, second)))))
      (comparisonTime first second) := by
  rw [initList_eq_cfg]
  have preparation :=
    prepare_evalsInTime false first second []
  have columns :=
    column_evalsInTime false first second []
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (3 * first.length + 2)
      (columnTime first second)
      (cfg .firstToken (columnState false)
        (productFirstFrame first ++ second)
        [] [] [])
      (cfg .columnFirst (columnState false)
        second [] first [])
      (some
        (Turing.haltList machine
          [binaryBorrowOut false first second]))
      preparation columns
  simpa [prodBitEncoding_encode,
    bitstringEncoding_encode,
    boolBitEncoding_encode,
    lessThanWords, comparisonTime,
    Nat.add_comm] using complete

/-- The word operation is strict comparison of the two represented natural
values, even when the words are not canonical encodings. -/
theorem lessThanWords_eq_decide
    (first second : List Bool) :
    lessThanWords (first, second) =
      decide
        (littleEndianValue first <
          littleEndianValue second) := by
  exact
    binaryBorrowOut_false_eq_decide_lt
      first second

/-- The column scan is linear in the combined word lengths. -/
theorem columnTime_le
    (first second : List Bool) :
    columnTime first second ≤
      2 * (first.length + second.length + 1) := by
  induction first generalizing second with
  | nil =>
      induction second with
      | nil =>
          simp [columnTime]
      | cons second seconds induction =>
          have tail := induction
          simp only [columnTime, List.length_cons,
            List.length_nil] at tail ⊢
          omega
  | cons first firsts induction =>
      cases second with
      | nil =>
          have tail := induction []
          simp only [columnTime, List.length_cons,
            List.length_nil] at tail ⊢
          omega
      | cons second seconds =>
          have tail := induction seconds
          simp only [columnTime, List.length_cons] at tail ⊢
          omega

/-- The full exact run fits the linear polynomial `3X+1` in encoded input
length. -/
theorem comparisonTime_le
    (first second : List Bool) :
    comparisonTime first second ≤
      3 *
          (prodBitEncoding
              bitstringEncoding bitstringEncoding).size
            (first, second) +
        1 := by
  have columns := columnTime_le first second
  simp only [prodBitEncoding_size,
    bitstringEncoding_size]
  unfold comparisonTime
  omega

/-- Explicit standard-machine witness for raw little-endian word
comparison. -/
noncomputable def lessThanWordsPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      (prodBitEncoding
        bitstringEncoding bitstringEncoding).encode
      boolBitEncoding.encode
      lessThanWords where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 3 * Polynomial.X + 1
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
            (3 * Polynomial.X + 1))
        (lessThanWords_evalsInTime first second)
        (by
          simp only [Polynomial.eval_add,
            Polynomial.eval_mul,
            Polynomial.eval_ofNat,
            Polynomial.eval_X]
          simpa [BitEncoding.size] using
            comparisonTime_le first second)
    convert run using 1 <;> simp

/-- Word comparison has constant one-bit encoded output size. -/
theorem lessThanWords_polynomialOutputSize :
    PolynomialOutputSize
      (prodBitEncoding
        bitstringEncoding bitstringEncoding)
      boolBitEncoding
      lessThanWords := by
  refine ⟨1, 0, ?_⟩
  intro words
  simp

/-- Little-endian word comparison reaches Undec.Core.Holant's standard polynomial-time
endpoint. -/
theorem lessThanWords_polytime :
    PolytimeComputable
      (prodBitEncoding
        bitstringEncoding bitstringEncoding)
      boolBitEncoding
      lessThanWords :=
  ⟨lessThanWordsPolytimeWitness⟩

end Undec.Core.Holant.Complexity.TM2BinaryComparison
