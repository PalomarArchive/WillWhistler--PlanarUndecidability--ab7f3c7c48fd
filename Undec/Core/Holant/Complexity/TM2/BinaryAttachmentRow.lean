module

public import Undec.Core.Holant.Complexity.TM2.BinaryAttachmentReflection
public import Undec.Core.Holant.Complexity.TM2.FramedList
public import Undec.Core.Holant.Complexity.TM2.Subroutine

/-!
# Shared-bound transformation of a framed attachment row

This module is the concrete unbounded client that motivates Undec.Core.Holant's
returning-subroutine layout.  Its input is a product of:

* one arbitrary little-endian boundary-count word; and
* one canonically framed list of arbitrary little-endian attachment words.

The caller parses and retains the boundary word once.  For each list frame,
it reconstructs the exact product input expected by the independently
audited one-entry attachment machine, invokes that machine as a returning
subroutine, frames the result, and prepends it to the output.  Consequently
this first phase computes the reverse of the pointwise-transformed row.
Generic framed-list reversal will restore row order in a separate
composition layer.

The separation is intentional:

* every attachment invocation is justified by the existing exact run;
* the host proof audits only product/list framing, retention of the shared
  boundary word, call/return configurations, and result framing;
* the resident boundary word is copied linearly once per element, never
  expanded into an unbounded nested semantic object.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryAttachmentRow

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- Independently audited one-entry subroutine. -/
abbrev inner : Turing.FinTM2 :=
  TM2BinaryAttachmentReflection.machine

/-- Caller-owned stacks.  All inner-machine stacks live in the disjoint
right summand supplied by `TM2Subroutine`. -/
inductive OuterStack
  | input
  | boundReverse
  | boundScratch
  | entryReverse
  | resultReverse
  | output
  deriving DecidableEq

instance : Fintype OuterStack where
  elems :=
    {.input, .boundReverse, .boundScratch,
      .entryReverse, .resultReverse, .output}
  complete stack := by
    cases stack <;> simp

/-- Caller phases around one-entry subroutine invocations. -/
inductive OuterLabel
  | initialise
  | firstToken
  | firstPayload
  | listToken
  | listPayload
  | listControl
  | moveEntry
  | pushDelimiter
  | buildBound
  | restoreBound
  | collect
  | beginFrame
  | emitFrame
  | dropBound
  deriving DecidableEq

instance : Fintype OuterLabel where
  elems :=
    {.initialise, .firstToken, .firstPayload,
      .listToken, .listPayload, .listControl,
      .moveEntry, .pushDelimiter, .buildBound,
      .restoreBound, .collect, .beginFrame,
      .emitFrame, .dropBound}
  complete label := by
    cases label <;> simp

/-- Every caller-owned stack stores Boolean symbols. -/
abbrev outerAlphabet (_ : OuterStack) : Type :=
  Bool

/-- Caller finite control buffers the most recently popped framing bit. -/
abbrev OuterState :=
  Option Bool

/-- Combined stack, alphabet, label, and state layouts. -/
abbrev Stack :=
  TM2Subroutine.Stack inner OuterStack

abbrev StackAlphabet :=
  TM2Subroutine.StackAlphabet inner outerAlphabet

abbrev Label :=
  TM2Subroutine.Label inner OuterLabel

abbrev State :=
  TM2Subroutine.State inner OuterState

/-- Store one caller framing bit without disturbing inner finite control. -/
def storeOuter
    (state : State)
    (value : Option Bool) : State :=
  (value, state.2)

/-- Reset both finite-control components at the public halt. -/
def resetState (_ : State) : State :=
  (none, inner.initialState)

/-- Caller program.  The `collect` label is also the return address used by
the embedded one-entry machine. -/
def outerProgram :
    OuterLabel →
      Turing.TM2.Stmt StackAlphabet Label State
  | .initialise =>
      .push (.inl .output) (fun _ => true)
        (.push (.inl .output) (fun _ => true)
          (.goto fun _ => .inl .firstToken))
  | .firstToken =>
      .pop (.inl .input) storeOuter
        (.branch (fun state => state.1.isSome)
          (.branch (fun state => state.1.getD false)
            (.goto fun _ => .inl .listToken)
            (.goto fun _ => .inl .firstPayload))
          .halt)
  | .firstPayload =>
      .pop (.inl .input) storeOuter
        (.branch (fun state => state.1.isSome)
          (.push (.inl .boundReverse)
            (fun state => state.1.getD false)
            (.goto fun _ => .inl .firstToken))
          .halt)
  | .listToken =>
      .pop (.inl .input) storeOuter
        (.branch (fun state => state.1.isSome)
          (.branch (fun state => state.1.getD false)
            (.goto fun _ => .inl .listControl)
            (.goto fun _ => .inl .listPayload))
          .halt)
  | .listPayload =>
      .pop (.inl .input) storeOuter
        (.branch (fun state => state.1.isSome)
          (.push (.inl .entryReverse)
            (fun state => state.1.getD false)
            (.goto fun _ => .inl .listToken))
          .halt)
  | .listControl =>
      .pop (.inl .input) storeOuter
        (.branch (fun state => state.1.isSome)
          (.branch (fun state => state.1.getD false)
            (.goto fun _ => .inl .dropBound)
            (.goto fun _ => .inl .moveEntry))
          .halt)
  | .moveEntry =>
      .pop (.inl .entryReverse) storeOuter
        (.branch (fun state => state.1.isSome)
          (.push
            (.inr TM2BinaryComparison.Stack.input)
            (fun state => state.1.getD false)
            (.goto fun _ => .inl .moveEntry))
          (.goto fun _ => .inl .pushDelimiter))
  | .pushDelimiter =>
      .push
        (.inr TM2BinaryComparison.Stack.input)
        (fun _ => true)
        (.goto fun _ => .inl .buildBound)
  | .buildBound =>
      .pop (.inl .boundReverse) storeOuter
        (.branch (fun state => state.1.isSome)
          (.push (.inl .boundScratch)
            (fun state => state.1.getD false)
            (.push
              (.inr TM2BinaryComparison.Stack.input)
              (fun state => state.1.getD false)
              (.push
                (.inr TM2BinaryComparison.Stack.input)
                (fun _ => false)
                (.goto fun _ => .inl .buildBound))))
          (.goto fun _ => .inl .restoreBound))
  | .restoreBound =>
      .pop (.inl .boundScratch) storeOuter
        (.branch (fun state => state.1.isSome)
          (.push (.inl .boundReverse)
            (fun state => state.1.getD false)
            (.goto fun _ => .inl .restoreBound))
          (.load
            (fun _ =>
              (none, inner.initialState))
            (.goto fun _ => .inr inner.main)))
  | .collect =>
      .pop
        (.inr TM2BinaryComparison.Stack.output)
        storeOuter
        (.branch (fun state => state.1.isSome)
          (.push (.inl .resultReverse)
            (fun state => state.1.getD false)
            (.goto fun _ => .inl .collect))
          (.goto fun _ => .inl .beginFrame))
  | .beginFrame =>
      .push (.inl .output) (fun _ => false)
        (.push (.inl .output) (fun _ => true)
          (.goto fun _ => .inl .emitFrame))
  | .emitFrame =>
      .pop (.inl .resultReverse) storeOuter
        (.branch (fun state => state.1.isSome)
          (.push (.inl .output)
            (fun state => state.1.getD false)
            (.push (.inl .output) (fun _ => false)
              (.goto fun _ => .inl .emitFrame)))
          (.goto fun _ => .inl .listToken))
  | .dropBound =>
      .pop (.inl .boundReverse) storeOuter
        (.branch (fun state => state.1.isSome)
          (.goto fun _ => .inl .dropBound)
          (.load resetState .halt))

/-- Complete row machine with a returning attachment-reflection
subroutine. -/
abbrev machine : Turing.FinTM2 := by
  letI : DecidableEq inner.K :=
    inner.kDecidableEq
  letI : Fintype inner.K :=
    inner.kFin
  letI : Fintype inner.Λ :=
    inner.ΛFin
  letI : Fintype inner.σ :=
    inner.σFin
  exact
    { K := Stack
      k₀ := .inl .input
      k₁ := .inl .output
      Γ := StackAlphabet
      Λ := Label
      main := .inl .initialise
      σ := State
      initialState :=
        (none, inner.initialState)
      m :=
        TM2Subroutine.program inner
          outerAlphabet .collect outerProgram }

/-- Caller stack invariant. -/
def callerStacks
    (input boundReverse boundScratch
      entryReverse resultReverse output :
      List Bool) :
    OuterStack → List Bool
  | .input => input
  | .boundReverse => boundReverse
  | .boundScratch => boundScratch
  | .entryReverse => entryReverse
  | .resultReverse => resultReverse
  | .output => output

/-- Inner stack invariant used at caller labels: only subroutine input and
output may be nonempty. -/
def innerIOStacks
    (input output : List Bool) :
    ∀ stack : inner.K, List (inner.Γ stack)
  | .input => input
  | .output => output
  | _ => []

/-- Complete disjoint stack invariant at caller-visible configurations. -/
@[simp]
def rowStacks
    (input boundReverse boundScratch
      entryReverse resultReverse output
      innerInput innerOutput : List Bool) :
    ∀ stack : Stack, List (StackAlphabet stack)
  | .inl .input => input
  | .inl .boundReverse => boundReverse
  | .inl .boundScratch => boundScratch
  | .inl .entryReverse => entryReverse
  | .inl .resultReverse => resultReverse
  | .inl .output => output
  | .inr .input => innerInput
  | .inr .output => innerOutput
  | .inr _ => []

theorem rowStacks_eq_liftStacks
    (input boundReverse boundScratch entryReverse
      resultReverse output innerInput innerOutput :
      List Bool) :
    rowStacks input boundReverse boundScratch
        entryReverse resultReverse output
        innerInput innerOutput =
      TM2Subroutine.liftStacks inner outerAlphabet
        (callerStacks input boundReverse boundScratch
          entryReverse resultReverse output)
        (innerIOStacks innerInput innerOutput) := by
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;> rfl
  | inr stack =>
      cases stack <;> rfl

theorem innerIOStacks_eq_initList_stacks
    (word : List Bool) :
    innerIOStacks word [] =
      (Turing.initList inner word).stk := by
  funext stack
  cases stack <;>
    simp [Turing.initList, innerIOStacks, inner]

theorem innerIOStacks_eq_haltList_stacks
    (word : List Bool) :
    innerIOStacks [] word =
      (Turing.haltList inner word).stk := by
  funext stack
  cases stack <;>
    simp [Turing.haltList, innerIOStacks, inner]

@[simp]
theorem rowStacks_input
    (input boundReverse boundScratch entryReverse
      resultReverse output innerInput innerOutput :
      List Bool) :
    rowStacks input boundReverse boundScratch
        entryReverse resultReverse output
        innerInput innerOutput
        (.inl .input) =
      input :=
  rfl

@[simp]
theorem rowStacks_boundReverse
    (input boundReverse boundScratch entryReverse
      resultReverse output innerInput innerOutput :
      List Bool) :
    rowStacks input boundReverse boundScratch
        entryReverse resultReverse output
        innerInput innerOutput
        (.inl .boundReverse) =
      boundReverse :=
  rfl

@[simp]
theorem rowStacks_boundScratch
    (input boundReverse boundScratch entryReverse
      resultReverse output innerInput innerOutput :
      List Bool) :
    rowStacks input boundReverse boundScratch
        entryReverse resultReverse output
        innerInput innerOutput
        (.inl .boundScratch) =
      boundScratch :=
  rfl

@[simp]
theorem rowStacks_entryReverse
    (input boundReverse boundScratch entryReverse
      resultReverse output innerInput innerOutput :
      List Bool) :
    rowStacks input boundReverse boundScratch
        entryReverse resultReverse output
        innerInput innerOutput
        (.inl .entryReverse) =
      entryReverse :=
  rfl

@[simp]
theorem rowStacks_resultReverse
    (input boundReverse boundScratch entryReverse
      resultReverse output innerInput innerOutput :
      List Bool) :
    rowStacks input boundReverse boundScratch
        entryReverse resultReverse output
        innerInput innerOutput
        (.inl .resultReverse) =
      resultReverse :=
  rfl

@[simp]
theorem rowStacks_output
    (input boundReverse boundScratch entryReverse
      resultReverse output innerInput innerOutput :
      List Bool) :
    rowStacks input boundReverse boundScratch
        entryReverse resultReverse output
        innerInput innerOutput
        (.inl .output) =
      output :=
  rfl

@[simp]
theorem rowStacks_innerInput
    (input boundReverse boundScratch entryReverse
      resultReverse output innerInput innerOutput :
      List Bool) :
    rowStacks input boundReverse boundScratch
        entryReverse resultReverse output
        innerInput innerOutput
        (.inr .input) =
      innerInput :=
  rfl

@[simp]
theorem rowStacks_innerOutput
    (input boundReverse boundScratch entryReverse
      resultReverse output innerInput innerOutput :
      List Bool) :
    rowStacks input boundReverse boundScratch
        entryReverse resultReverse output
        innerInput innerOutput
        (.inr .output) =
      innerOutput :=
  rfl

/-- Caller-visible configuration exposing all resident words. -/
def cfg
    (label : Label)
    (buffer : OuterState)
    (input boundReverse boundScratch
      entryReverse resultReverse output
      innerInput innerOutput : List Bool) :
    machine.Cfg where
  l := some label
  var := (buffer, inner.initialState)
  stk :=
    rowStacks input boundReverse boundScratch
      entryReverse resultReverse output
      innerInput innerOutput

/-! ## Stack update equations -/

@[simp]
theorem rowStacks_update_input
    (input replacement boundReverse boundScratch
      entryReverse resultReverse output innerInput innerOutput :
      List Bool) :
    Function.update
        (rowStacks input boundReverse boundScratch
          entryReverse resultReverse output
          innerInput innerOutput)
        (.inl .input) replacement =
      rowStacks replacement boundReverse boundScratch
        entryReverse resultReverse output
        innerInput innerOutput := by
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;>
        simp [rowStacks]
  | inr stack =>
      cases stack <;>
        simp [rowStacks]

@[simp]
theorem rowStacks_update_boundReverse
    (input boundReverse replacement boundScratch
      entryReverse resultReverse output innerInput innerOutput :
      List Bool) :
    Function.update
        (rowStacks input boundReverse boundScratch
          entryReverse resultReverse output
          innerInput innerOutput)
        (.inl .boundReverse) replacement =
      rowStacks input replacement boundScratch
        entryReverse resultReverse output
        innerInput innerOutput := by
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;>
        simp [rowStacks]
  | inr stack =>
      cases stack <;>
        simp [rowStacks]

@[simp]
theorem rowStacks_update_boundScratch
    (input boundReverse boundScratch replacement
      entryReverse resultReverse output innerInput innerOutput :
      List Bool) :
    Function.update
        (rowStacks input boundReverse boundScratch
          entryReverse resultReverse output
          innerInput innerOutput)
        (.inl .boundScratch) replacement =
      rowStacks input boundReverse replacement
        entryReverse resultReverse output
        innerInput innerOutput := by
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;>
        simp [rowStacks]
  | inr stack =>
      cases stack <;>
        simp [rowStacks]

@[simp]
theorem rowStacks_update_entryReverse
    (input boundReverse boundScratch entryReverse
      replacement resultReverse output innerInput innerOutput :
      List Bool) :
    Function.update
        (rowStacks input boundReverse boundScratch
          entryReverse resultReverse output
          innerInput innerOutput)
        (.inl .entryReverse) replacement =
      rowStacks input boundReverse boundScratch
        replacement resultReverse output
        innerInput innerOutput := by
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;>
        simp [rowStacks]
  | inr stack =>
      cases stack <;>
        simp [rowStacks]

@[simp]
theorem rowStacks_update_resultReverse
    (input boundReverse boundScratch entryReverse
      resultReverse replacement output innerInput innerOutput :
      List Bool) :
    Function.update
        (rowStacks input boundReverse boundScratch
          entryReverse resultReverse output
          innerInput innerOutput)
        (.inl .resultReverse) replacement =
      rowStacks input boundReverse boundScratch
        entryReverse replacement output
        innerInput innerOutput := by
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;>
        simp [rowStacks]
  | inr stack =>
      cases stack <;>
        simp [rowStacks]

@[simp]
theorem rowStacks_update_output
    (input boundReverse boundScratch entryReverse
      resultReverse output replacement innerInput innerOutput :
      List Bool) :
    Function.update
        (rowStacks input boundReverse boundScratch
          entryReverse resultReverse output
          innerInput innerOutput)
        (.inl .output) replacement =
      rowStacks input boundReverse boundScratch
        entryReverse resultReverse replacement
        innerInput innerOutput := by
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;>
        simp [rowStacks]
  | inr stack =>
      cases stack <;>
        simp [rowStacks]

@[simp]
theorem rowStacks_update_innerInput
    (input boundReverse boundScratch entryReverse
      resultReverse output innerInput replacement innerOutput :
      List Bool) :
    Function.update
        (rowStacks input boundReverse boundScratch
          entryReverse resultReverse output
          innerInput innerOutput)
        (.inr .input) replacement =
      rowStacks input boundReverse boundScratch
        entryReverse resultReverse output
        replacement innerOutput := by
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;>
        simp [rowStacks]
  | inr stack =>
      cases stack <;>
        simp [rowStacks]

@[simp]
theorem rowStacks_update_innerOutput
    (input boundReverse boundScratch entryReverse
      resultReverse output innerInput innerOutput replacement :
      List Bool) :
    Function.update
        (rowStacks input boundReverse boundScratch
          entryReverse resultReverse output
          innerInput innerOutput)
        (.inr .output) replacement =
      rowStacks input boundReverse boundScratch
        entryReverse resultReverse output
        innerInput replacement := by
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;>
        simp [rowStacks]
  | inr stack =>
      cases stack <;>
        simp [rowStacks]

/-! ## Initial configuration and local caller transitions -/

theorem initList_eq_cfg
    (word : List Bool) :
    Turing.initList machine word =
      cfg (.inl .initialise) none
        word [] [] [] [] [] [] [] := by
  unfold Turing.initList cfg rowStacks
    machine
  congr 1
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;>
        rfl
  | inr stack =>
      cases stack <;>
        rfl

theorem step_initialise
    (input : List Bool) :
    machine.step
        (cfg (.inl .initialise) none
          input [] [] [] [] [] [] []) =
      some
        (cfg (.inl .firstToken) none
          input [] [] [] [] [true, true] [] []) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg]
  rw [rowStacks_update_output]
  rfl

theorem step_firstToken_payload
    (buffer : OuterState)
    (bit : Bool)
    (remaining boundReverse boundScratch
      entryReverse resultReverse output innerInput innerOutput :
      List Bool) :
    machine.step
        (cfg (.inl .firstToken) buffer
          (false :: bit :: remaining)
          boundReverse boundScratch
          entryReverse resultReverse output
          innerInput innerOutput) =
      some
        (cfg (.inl .firstPayload) (some false)
          (bit :: remaining)
          boundReverse boundScratch
          entryReverse resultReverse output
          innerInput innerOutput) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rw [rowStacks_update_input]
  rfl

theorem step_firstPayload
    (buffer : OuterState)
    (bit : Bool)
    (remaining boundReverse boundScratch
      entryReverse resultReverse output innerInput innerOutput :
      List Bool) :
    machine.step
        (cfg (.inl .firstPayload) buffer
          (bit :: remaining)
          boundReverse boundScratch
          entryReverse resultReverse output
          innerInput innerOutput) =
      some
        (cfg (.inl .firstToken) (some bit)
          remaining (bit :: boundReverse) boundScratch
          entryReverse resultReverse output
          innerInput innerOutput) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rw [rowStacks_update_input,
    rowStacks_update_boundReverse]
  rfl

theorem step_firstToken_delimiter
    (buffer : OuterState)
    (remaining boundReverse boundScratch
      entryReverse resultReverse output innerInput innerOutput :
      List Bool) :
    machine.step
        (cfg (.inl .firstToken) buffer
          (true :: remaining)
          boundReverse boundScratch
          entryReverse resultReverse output
          innerInput innerOutput) =
      some
        (cfg (.inl .listToken) (some true)
          remaining boundReverse boundScratch
          entryReverse resultReverse output
          innerInput innerOutput) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rw [rowStacks_update_input]
  rfl

theorem step_listToken_payload
    (buffer : OuterState)
    (bit : Bool)
    (remaining boundReverse boundScratch
      entryReverse resultReverse output innerInput innerOutput :
      List Bool) :
    machine.step
        (cfg (.inl .listToken) buffer
          (false :: bit :: remaining)
          boundReverse boundScratch
          entryReverse resultReverse output
          innerInput innerOutput) =
      some
        (cfg (.inl .listPayload) (some false)
          (bit :: remaining)
          boundReverse boundScratch
          entryReverse resultReverse output
          innerInput innerOutput) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rw [rowStacks_update_input]
  rfl

theorem step_listPayload
    (buffer : OuterState)
    (bit : Bool)
    (remaining boundReverse boundScratch
      entryReverse resultReverse output innerInput innerOutput :
      List Bool) :
    machine.step
        (cfg (.inl .listPayload) buffer
          (bit :: remaining)
          boundReverse boundScratch
          entryReverse resultReverse output
          innerInput innerOutput) =
      some
        (cfg (.inl .listToken) (some bit)
          remaining boundReverse boundScratch
          (bit :: entryReverse) resultReverse output
          innerInput innerOutput) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rw [rowStacks_update_input,
    rowStacks_update_entryReverse]
  rfl

theorem step_listToken_control
    (buffer : OuterState)
    (second : Bool)
    (remaining boundReverse boundScratch
      entryReverse resultReverse output innerInput innerOutput :
      List Bool) :
    machine.step
        (cfg (.inl .listToken) buffer
          (true :: second :: remaining)
          boundReverse boundScratch
          entryReverse resultReverse output
          innerInput innerOutput) =
      some
        (cfg (.inl .listControl) (some true)
          (second :: remaining)
          boundReverse boundScratch
          entryReverse resultReverse output
          innerInput innerOutput) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rw [rowStacks_update_input]
  rfl

theorem step_listControl_separator
    (buffer : OuterState)
    (remaining boundReverse entryReverse output :
      List Bool) :
    machine.step
        (cfg (.inl .listControl) buffer
          (false :: remaining)
          boundReverse [] entryReverse [] output [] []) =
      some
        (cfg (.inl .moveEntry) (some false)
          remaining boundReverse [] entryReverse []
          output [] []) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rw [rowStacks_update_input]
  rfl

theorem step_listControl_finish
    (buffer : OuterState)
    (boundReverse output : List Bool) :
    machine.step
        (cfg (.inl .listControl) buffer
          [true] boundReverse [] [] [] output [] []) =
      some
        (cfg (.inl .dropBound) (some true)
          [] boundReverse [] [] [] output [] []) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rw [rowStacks_update_input]
  rfl

theorem step_moveEntry_cons
    (buffer : OuterState)
    (bit : Bool)
    (remaining input boundReverse output innerInput :
      List Bool) :
    machine.step
        (cfg (.inl .moveEntry) buffer input
          boundReverse [] (bit :: remaining) [] output
          innerInput []) =
      some
        (cfg (.inl .moveEntry) (some bit) input
          boundReverse [] remaining [] output
          (bit :: innerInput) []) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rw [rowStacks_update_entryReverse,
    rowStacks_update_innerInput]
  rfl

theorem step_moveEntry_nil
    (buffer : OuterState)
    (input boundReverse output innerInput :
      List Bool) :
    machine.step
        (cfg (.inl .moveEntry) buffer input
          boundReverse [] [] [] output innerInput []) =
      some
        (cfg (.inl .pushDelimiter) none input
          boundReverse [] [] [] output innerInput []) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rw [rowStacks_update_entryReverse]
  rfl

theorem step_pushDelimiter
    (buffer : OuterState)
    (input boundReverse output innerInput :
      List Bool) :
    machine.step
        (cfg (.inl .pushDelimiter) buffer input
          boundReverse [] [] [] output innerInput []) =
      some
        (cfg (.inl .buildBound) buffer input
          boundReverse [] [] [] output
          (true :: innerInput) []) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg]
  rw [rowStacks_update_innerInput]
  rfl

theorem step_buildBound_cons
    (buffer : OuterState)
    (bit : Bool)
    (remaining input boundScratch output innerInput :
      List Bool) :
    machine.step
        (cfg (.inl .buildBound) buffer input
          (bit :: remaining) boundScratch [] [] output
          innerInput []) =
      some
        (cfg (.inl .buildBound) (some bit) input
          remaining (bit :: boundScratch) [] [] output
          (false :: bit :: innerInput) []) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rw [rowStacks_update_boundReverse,
    rowStacks_update_boundScratch,
    rowStacks_update_innerInput]
  rfl

theorem step_buildBound_nil
    (buffer : OuterState)
    (input boundScratch output innerInput :
      List Bool) :
    machine.step
        (cfg (.inl .buildBound) buffer input
          [] boundScratch [] [] output innerInput []) =
      some
        (cfg (.inl .restoreBound) none input
          [] boundScratch [] [] output innerInput []) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rw [rowStacks_update_boundReverse]
  rfl

theorem step_restoreBound_cons
    (buffer : OuterState)
    (bit : Bool)
    (remaining input boundReverse output innerInput :
      List Bool) :
    machine.step
        (cfg (.inl .restoreBound) buffer input
          boundReverse (bit :: remaining) [] [] output
          innerInput []) =
      some
        (cfg (.inl .restoreBound) (some bit) input
          (bit :: boundReverse) remaining [] [] output
          innerInput []) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rw [rowStacks_update_boundScratch,
    rowStacks_update_boundReverse]
  rfl

theorem step_restoreBound_nil
    (buffer : OuterState)
    (input boundReverse output innerInput :
      List Bool) :
    machine.step
        (cfg (.inl .restoreBound) buffer input
          boundReverse [] [] [] output innerInput []) =
      some
        (cfg (.inr inner.main) none input
          boundReverse [] [] [] output innerInput []) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rw [rowStacks_update_boundScratch]
  rfl

theorem step_collect_cons
    (buffer : OuterState)
    (bit : Bool)
    (remaining input boundReverse resultReverse output :
      List Bool) :
    machine.step
        (cfg (.inl .collect) buffer input
          boundReverse [] [] resultReverse output
          [] (bit :: remaining)) =
      some
        (cfg (.inl .collect) (some bit) input
          boundReverse [] [] (bit :: resultReverse) output
          [] remaining) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rw [rowStacks_update_innerOutput,
    rowStacks_update_resultReverse]
  rfl

theorem step_collect_nil
    (buffer : OuterState)
    (input boundReverse resultReverse output :
      List Bool) :
    machine.step
        (cfg (.inl .collect) buffer input
          boundReverse [] [] resultReverse output [] []) =
      some
        (cfg (.inl .beginFrame) none input
          boundReverse [] [] resultReverse output [] []) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rw [rowStacks_update_innerOutput]
  rfl

theorem step_beginFrame
    (buffer : OuterState)
    (input boundReverse resultReverse output :
      List Bool) :
    machine.step
        (cfg (.inl .beginFrame) buffer input
          boundReverse [] [] resultReverse output [] []) =
      some
        (cfg (.inl .emitFrame) buffer input
          boundReverse [] [] resultReverse
          (true :: false :: output) [] []) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg]
  rw [rowStacks_update_output]
  rfl

theorem step_emitFrame_cons
    (buffer : OuterState)
    (bit : Bool)
    (remaining input boundReverse output :
      List Bool) :
    machine.step
        (cfg (.inl .emitFrame) buffer input
          boundReverse [] [] (bit :: remaining) output [] []) =
      some
        (cfg (.inl .emitFrame) (some bit) input
          boundReverse [] [] remaining
          (false :: bit :: output) [] []) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rw [rowStacks_update_resultReverse,
    rowStacks_update_output]
  rfl

theorem step_emitFrame_nil
    (buffer : OuterState)
    (input boundReverse output : List Bool) :
    machine.step
        (cfg (.inl .emitFrame) buffer input
          boundReverse [] [] [] output [] []) =
      some
        (cfg (.inl .listToken) none input
          boundReverse [] [] [] output [] []) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rw [rowStacks_update_resultReverse]
  rfl

theorem step_dropBound_cons
    (buffer : OuterState)
    (bit : Bool)
    (remaining output : List Bool) :
    machine.step
        (cfg (.inl .dropBound) buffer []
          (bit :: remaining) [] [] [] output [] []) =
      some
        (cfg (.inl .dropBound) (some bit) []
          remaining [] [] [] output [] []) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rw [rowStacks_update_boundReverse]
  rfl

theorem step_dropBound_nil
    (buffer : OuterState)
    (output : List Bool) :
    machine.step
        (cfg (.inl .dropBound) buffer []
          [] [] [] [] output [] []) =
      some (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    Turing.haltList,
    machine, outerProgram,
    TM2Subroutine.program, cfg, resetState,
    rowStacks, storeOuter]
  rw [rowStacks_update_boundReverse]
  congr 2
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;> rfl
  | inr stack =>
      cases stack <;> rfl

/-! ## Exact caller phase runs -/

/-- The product's first frame uses the same doubled payload as list
elements, followed by its one-bit delimiter. -/
theorem productFirstFrame_eq_payload_append
    (word : List Bool) :
    productFirstFrame word =
      framedListPayload word ++ [true] := by
  induction word with
  | nil =>
      rfl
  | cons bit word induction =>
      simp [productFirstFrame,
        framedListPayload, induction]

/-- Parse the retained first component once, in exactly two transitions per
payload bit plus its delimiter transition. -/
def scanFirst_evalsInTime
    (buffer : OuterState)
    (first remaining stored output :
      List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .firstToken) buffer
        (productFirstFrame first ++ remaining)
        stored [] [] [] output [] [])
      (some
        (cfg (.inl .listToken) (some true)
          remaining (first.reverse ++ stored)
          [] [] [] output [] []))
      (2 * first.length + 1) := by
  induction first generalizing buffer stored with
  | nil =>
      simpa [productFirstFrame] using
        (evalsToInTime_one machine.step
          (step_firstToken_delimiter buffer
            remaining stored [] [] [] output [] []))
  | cons bit first induction =>
      have tokenStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg (.inl .firstToken) buffer
              (productFirstFrame (bit :: first) ++
                remaining)
              stored [] [] [] output [] [])
            (some
              (cfg (.inl .firstPayload) (some false)
                (bit :: productFirstFrame first ++
                  remaining)
                stored [] [] [] output [] []))
            1 :=
        evalsToInTime_one machine.step
          (by
            simpa [productFirstFrame,
                List.append_assoc] using
              (step_firstToken_payload buffer bit
                (productFirstFrame first ++ remaining)
                stored [] [] [] output [] []))
      have payloadStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg (.inl .firstPayload) (some false)
              (bit :: productFirstFrame first ++
                remaining)
              stored [] [] [] output [] [])
            (some
              (cfg (.inl .firstToken) (some bit)
                (productFirstFrame first ++ remaining)
                (bit :: stored) [] [] [] output [] []))
            1 :=
        evalsToInTime_one machine.step
          (step_firstPayload (some false) bit
            (productFirstFrame first ++ remaining)
            stored [] [] [] output [] [])
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg (.inl .firstToken) buffer
            (productFirstFrame (bit :: first) ++
              remaining)
            stored [] [] [] output [] [])
          (cfg (.inl .firstPayload) (some false)
            (bit :: productFirstFrame first ++
              remaining)
            stored [] [] [] output [] [])
          (some
            (cfg (.inl .firstToken) (some bit)
              (productFirstFrame first ++ remaining)
              (bit :: stored) [] [] [] output [] []))
          tokenStep payloadStep
      have tailRun :=
        induction (some bit) (bit :: stored)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 2 (2 * first.length + 1)
          (cfg (.inl .firstToken) buffer
            (productFirstFrame (bit :: first) ++
              remaining)
            stored [] [] [] output [] [])
          (cfg (.inl .firstToken) (some bit)
            (productFirstFrame first ++ remaining)
            (bit :: stored) [] [] [] output [] [])
          (some
            (cfg (.inl .listToken) (some true)
              remaining
              (first.reverse ++ bit :: stored)
              [] [] [] output [] []))
          (by simpa using firstTwo)
          tailRun
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc, Nat.mul_add]

/-- Scan one complete framed attachment payload into reverse order. -/
def scanEntry_evalsInTime
    (buffer : OuterState)
    (entry remaining boundReverse stored output :
      List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .listToken) buffer
        (TM2FramedList.payloadFrame entry ++ remaining)
        boundReverse [] stored [] output [] [])
      (some
        (cfg (.inl .moveEntry) (some false)
          remaining boundReverse []
          (entry.reverse ++ stored) []
          output [] []))
      (TM2FramedList.payloadFrame entry).length := by
  induction entry generalizing buffer stored with
  | nil =>
      have tokenStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg (.inl .listToken) buffer
              (TM2FramedList.payloadFrame [] ++
                remaining)
              boundReverse [] stored [] output [] [])
            (some
              (cfg (.inl .listControl) (some true)
                (false :: remaining)
                boundReverse [] stored [] output [] []))
            1 :=
        evalsToInTime_one machine.step
          (by
            simpa [TM2FramedList.payloadFrame] using
              (step_listToken_control buffer false
                remaining boundReverse [] stored []
                output [] []))
      have controlStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg (.inl .listControl) (some true)
              (false :: remaining)
              boundReverse [] stored [] output [] [])
            (some
              (cfg (.inl .moveEntry) (some false)
                remaining boundReverse []
                stored [] output [] []))
            1 :=
        evalsToInTime_one machine.step
          (step_listControl_separator
            (some true) remaining
            boundReverse stored output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg (.inl .listToken) buffer
            (TM2FramedList.payloadFrame [] ++ remaining)
            boundReverse [] stored [] output [] [])
          (cfg (.inl .listControl) (some true)
            (false :: remaining)
            boundReverse [] stored [] output [] [])
          (some
            (cfg (.inl .moveEntry) (some false)
              remaining boundReverse []
              stored [] output [] []))
          tokenStep controlStep
      simpa [TM2FramedList.payloadFrame] using complete
  | cons bit entry induction =>
      have tokenStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg (.inl .listToken) buffer
              (TM2FramedList.payloadFrame
                  (bit :: entry) ++ remaining)
              boundReverse [] stored [] output [] [])
            (some
              (cfg (.inl .listPayload) (some false)
                (bit ::
                  TM2FramedList.payloadFrame entry ++
                    remaining)
                boundReverse [] stored [] output [] []))
            1 :=
        evalsToInTime_one machine.step
          (by
            simpa [TM2FramedList.payloadFrame,
                List.append_assoc] using
              (step_listToken_payload buffer bit
                (TM2FramedList.payloadFrame entry ++
                  remaining)
                boundReverse [] stored []
                output [] []))
      have payloadStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg (.inl .listPayload) (some false)
              (bit ::
                TM2FramedList.payloadFrame entry ++
                  remaining)
              boundReverse [] stored [] output [] [])
            (some
              (cfg (.inl .listToken) (some bit)
                (TM2FramedList.payloadFrame entry ++
                  remaining)
                boundReverse [] (bit :: stored) []
                output [] []))
            1 :=
        evalsToInTime_one machine.step
          (step_listPayload (some false) bit
            (TM2FramedList.payloadFrame entry ++
              remaining)
            boundReverse [] stored [] output [] [])
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 1
          (cfg (.inl .listToken) buffer
            (TM2FramedList.payloadFrame
                (bit :: entry) ++ remaining)
            boundReverse [] stored [] output [] [])
          (cfg (.inl .listPayload) (some false)
            (bit ::
              TM2FramedList.payloadFrame entry ++
                remaining)
            boundReverse [] stored [] output [] [])
          (some
            (cfg (.inl .listToken) (some bit)
              (TM2FramedList.payloadFrame entry ++
                remaining)
              boundReverse [] (bit :: stored) []
              output [] []))
          tokenStep payloadStep
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 2
          (TM2FramedList.payloadFrame entry).length
          (cfg (.inl .listToken) buffer
            (TM2FramedList.payloadFrame
                (bit :: entry) ++ remaining)
            boundReverse [] stored [] output [] [])
          (cfg (.inl .listToken) (some bit)
            (TM2FramedList.payloadFrame entry ++
              remaining)
            boundReverse [] (bit :: stored) []
            output [] [])
          (some
            (cfg (.inl .moveEntry) (some false)
              remaining boundReverse []
              (entry.reverse ++ bit :: stored) []
              output [] []))
          (by simpa using firstTwo)
          (induction (some bit) (bit :: stored))
      convert complete using 1
      · simp [List.reverse_cons,
          List.append_assoc]
      · simp [TM2FramedList.payloadFrame]

/-- Reverse the parsed attachment payload onto the inner input stack. -/
def moveEntry_evalsInTime
    (buffer : OuterState)
    (stored input boundReverse output innerInput :
      List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .moveEntry) buffer input
        boundReverse [] stored [] output innerInput [])
      (some
        (cfg (.inl .pushDelimiter) none input
          boundReverse [] [] [] output
          (stored.reverse ++ innerInput) []))
      (stored.length + 1) := by
  induction stored generalizing buffer innerInput with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_moveEntry_nil buffer input
            boundReverse output innerInput))
  | cons bit stored induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg (.inl .moveEntry) buffer input
              boundReverse [] (bit :: stored) []
              output innerInput [])
            (some
              (cfg (.inl .moveEntry) (some bit) input
                boundReverse [] stored [] output
                (bit :: innerInput) []))
            1 :=
        evalsToInTime_one machine.step
          (step_moveEntry_cons buffer bit stored
            input boundReverse output innerInput)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          (cfg (.inl .moveEntry) buffer input
            boundReverse [] (bit :: stored) []
            output innerInput [])
          (cfg (.inl .moveEntry) (some bit) input
            boundReverse [] stored [] output
            (bit :: innerInput) [])
          (some
            (cfg (.inl .pushDelimiter) none input
              boundReverse [] [] [] output
              (stored.reverse ++ bit :: innerInput) []))
          firstStep
          (induction (some bit) (bit :: innerInput))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

/-- Build the doubled first-component frame while copying every retained
boundary bit to a restoration stack. -/
def buildBound_evalsInTime
    (buffer : OuterState)
    (stored input boundScratch output innerInput :
      List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .buildBound) buffer input
        stored boundScratch [] [] output innerInput [])
      (some
        (cfg (.inl .restoreBound) none input
          [] (stored.reverse ++ boundScratch)
          [] [] output
          (framedListPayload stored.reverse ++
            innerInput) []))
      (stored.length + 1) := by
  induction stored generalizing buffer boundScratch innerInput with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_buildBound_nil buffer input
            boundScratch output innerInput))
  | cons bit stored induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg (.inl .buildBound) buffer input
              (bit :: stored) boundScratch [] []
              output innerInput [])
            (some
              (cfg (.inl .buildBound) (some bit) input
                stored (bit :: boundScratch) [] []
                output (false :: bit :: innerInput) []))
            1 :=
        evalsToInTime_one machine.step
          (step_buildBound_cons buffer bit stored
            input boundScratch output innerInput)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          (cfg (.inl .buildBound) buffer input
            (bit :: stored) boundScratch [] []
            output innerInput [])
          (cfg (.inl .buildBound) (some bit) input
            stored (bit :: boundScratch) [] []
            output (false :: bit :: innerInput) [])
          (some
            (cfg (.inl .restoreBound) none input
              []
              (stored.reverse ++ bit :: boundScratch)
              [] [] output
              (framedListPayload stored.reverse ++
                false :: bit :: innerInput) []))
          firstStep
          (induction (some bit)
            (bit :: boundScratch)
            (false :: bit :: innerInput))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc,
          framedListPayload_append]

/-- Restore the retained boundary word and enter the inner machine's main
label with its initial finite state. -/
def restoreBound_evalsInTime
    (buffer : OuterState)
    (stored input boundReverse output innerInput :
      List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .restoreBound) buffer input
        boundReverse stored [] [] output innerInput [])
      (some
        (cfg (.inr inner.main) none input
          (stored.reverse ++ boundReverse)
          [] [] [] output innerInput []))
      (stored.length + 1) := by
  induction stored generalizing buffer boundReverse with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_restoreBound_nil buffer input
            boundReverse output innerInput))
  | cons bit stored induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg (.inl .restoreBound) buffer input
              boundReverse (bit :: stored) [] []
              output innerInput [])
            (some
              (cfg (.inl .restoreBound) (some bit) input
                (bit :: boundReverse) stored [] []
                output innerInput []))
            1 :=
        evalsToInTime_one machine.step
          (step_restoreBound_cons buffer bit stored
            input boundReverse output innerInput)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          (cfg (.inl .restoreBound) buffer input
            boundReverse (bit :: stored) [] []
            output innerInput [])
          (cfg (.inl .restoreBound) (some bit) input
            (bit :: boundReverse) stored [] []
            output innerInput [])
          (some
            (cfg (.inr inner.main) none input
              (stored.reverse ++ bit :: boundReverse)
              [] [] [] output innerInput []))
          firstStep
          (induction (some bit)
            (bit :: boundReverse))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

/-- Prepare the exact product input consumed by the one-entry
subroutine. -/
def prepareCall_evalsInTime
    (buffer : OuterState)
    (boundary entry input output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .moveEntry) buffer input
        boundary.reverse [] entry.reverse [] output [] [])
      (some
        (cfg (.inr inner.main) none input
          boundary.reverse [] [] [] output
          (productFirstFrame boundary ++ entry) []))
      ((entry.length + 1) + 1 +
        (boundary.length + 1) +
        (boundary.length + 1)) := by
  have move :=
    moveEntry_evalsInTime buffer entry.reverse
      input boundary.reverse output []
  have delimiter :
      StateTransition.EvalsToInTime
        machine.step
        (cfg (.inl .pushDelimiter) none input
          boundary.reverse [] [] [] output entry [])
        (some
          (cfg (.inl .buildBound) none input
            boundary.reverse [] [] [] output
            (true :: entry) []))
        1 :=
    evalsToInTime_one machine.step
      (step_pushDelimiter none input
        boundary.reverse output entry)
  have build :=
    buildBound_evalsInTime none boundary.reverse
      input [] output (true :: entry)
  have restore :=
    restoreBound_evalsInTime none boundary
      input [] output
      (framedListPayload boundary ++ true :: entry)
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (entry.reverse.length + 1) 1
      (cfg (.inl .moveEntry) buffer input
        boundary.reverse [] entry.reverse [] output [] [])
      (cfg (.inl .pushDelimiter) none input
        boundary.reverse [] [] [] output entry [])
      (some
        (cfg (.inl .buildBound) none input
          boundary.reverse [] [] [] output
          (true :: entry) []))
      (by simpa using move)
      delimiter
  have firstThree :=
    StateTransition.EvalsToInTime.trans
      machine.step
      ((entry.reverse.length + 1) + 1)
      (boundary.reverse.length + 1)
      (cfg (.inl .moveEntry) buffer input
        boundary.reverse [] entry.reverse [] output [] [])
      (cfg (.inl .buildBound) none input
        boundary.reverse [] [] [] output
        (true :: entry) [])
      (some
        (cfg (.inl .restoreBound) none input
          [] boundary [] [] output
          (framedListPayload boundary ++
            true :: entry) []))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstTwo)
      (by simpa using build)
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      ((entry.reverse.length + 1) + 1 +
        (boundary.reverse.length + 1))
      (boundary.length + 1)
      (cfg (.inl .moveEntry) buffer input
        boundary.reverse [] entry.reverse [] output [] [])
      (cfg (.inl .restoreBound) none input
        [] boundary [] [] output
        (framedListPayload boundary ++
          true :: entry) [])
      (some
        (cfg (.inr inner.main) none input
          boundary.reverse [] [] [] output
          (productFirstFrame boundary ++ entry) []))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstThree)
      (by
        simpa [productFirstFrame_eq_payload_append,
          List.append_assoc] using restore)
  simpa [Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

/-! ## Exact subroutine invocation -/

/-- Invoke the independently audited one-entry machine without changing
any caller-owned word. -/
def invoke_evalsInTime
    (boundary entry input output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inr inner.main) none input
        boundary.reverse [] [] [] output
        (productFirstFrame boundary ++ entry) [])
      (some
        (cfg (.inl .collect) none input
          boundary.reverse [] [] [] output []
          (TM2BinaryAttachmentReflection.attachmentReflectionWords
            (boundary, entry))))
      (TM2BinaryAttachmentReflection.attachmentTime
        boundary entry) := by
  have run :=
    TM2BinaryAttachmentReflection.attachmentReflectionWords_evalsInTime
      boundary entry
  have lifted :=
    TM2Subroutine.evalsInTime inner
      outerAlphabet .collect outerProgram
      none
      (callerStacks input boundary.reverse
        [] [] [] output)
      run
  simpa [Turing.FinTM2.Cfg,
    Turing.FinTM2.step, machine,
    cfg, rowStacks_eq_liftStacks,
    innerIOStacks_eq_initList_stacks,
    innerIOStacks_eq_haltList_stacks,
    TM2Subroutine.liftCfg,
    Turing.initList, Turing.haltList,
    inner,
    prodBitEncoding_encode,
    bitstringEncoding_encode] using lifted

/-! ## Result framing and one-element runs -/

/-- Collect the inner output word in reverse order. -/
def collect_evalsInTime
    (buffer : OuterState)
    (result input boundReverse stored output :
      List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .collect) buffer input
        boundReverse [] [] stored output [] result)
      (some
        (cfg (.inl .beginFrame) none input
          boundReverse [] []
          (result.reverse ++ stored)
          output [] []))
      (result.length + 1) := by
  induction result generalizing buffer stored with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_collect_nil buffer input
            boundReverse stored output))
  | cons bit result induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg (.inl .collect) buffer input
              boundReverse [] [] stored output []
              (bit :: result))
            (some
              (cfg (.inl .collect) (some bit) input
                boundReverse [] [] (bit :: stored)
                output [] result))
            1 :=
        evalsToInTime_one machine.step
          (step_collect_cons buffer bit result
            input boundReverse stored output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (result.length + 1)
          (cfg (.inl .collect) buffer input
            boundReverse [] [] stored output []
            (bit :: result))
          (cfg (.inl .collect) (some bit) input
            boundReverse [] [] (bit :: stored)
            output [] result)
          (some
            (cfg (.inl .beginFrame) none input
              boundReverse [] []
              (result.reverse ++ bit :: stored)
              output [] []))
          firstStep
          (induction (some bit) (bit :: stored))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

/-- Emit one reverse-stored result as a canonical opaque payload frame. -/
def emitFrame_evalsInTime
    (buffer : OuterState)
    (stored input boundReverse output :
      List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .emitFrame) buffer input
        boundReverse [] [] stored output [] [])
      (some
        (cfg (.inl .listToken) none input
          boundReverse [] [] []
          (framedListPayload stored.reverse ++ output)
          [] []))
      (stored.length + 1) := by
  induction stored generalizing buffer output with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_emitFrame_nil buffer input
            boundReverse output))
  | cons bit stored induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg (.inl .emitFrame) buffer input
              boundReverse [] [] (bit :: stored)
              output [] [])
            (some
              (cfg (.inl .emitFrame) (some bit) input
                boundReverse [] [] stored
                (false :: bit :: output) [] []))
            1 :=
        evalsToInTime_one machine.step
          (step_emitFrame_cons buffer bit stored
            input boundReverse output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          (cfg (.inl .emitFrame) buffer input
            boundReverse [] [] (bit :: stored)
            output [] [])
          (cfg (.inl .emitFrame) (some bit) input
            boundReverse [] [] stored
            (false :: bit :: output) [] [])
          (some
            (cfg (.inl .listToken) none input
              boundReverse [] [] []
              (framedListPayload stored.reverse ++
                false :: bit :: output)
              [] []))
          firstStep
          (induction (some bit)
            (false :: bit :: output))
      convert complete using 1 <;>
        simp [List.reverse_cons, framedListPayload_append,
          List.append_assoc]

/-- Collect and frame one inner result, prepending its complete element
frame to the caller's existing output. -/
def frameResult_evalsInTime
    (buffer : OuterState)
    (result input boundReverse output :
      List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .collect) buffer input
        boundReverse [] [] [] output [] result)
      (some
        (cfg (.inl .listToken) none input
          boundReverse [] [] []
          (framedListElement bitstringEncoding result ++
            output)
          [] []))
      ((result.length + 1) + 1 +
        (result.length + 1)) := by
  have collect :=
    collect_evalsInTime buffer result
      input boundReverse [] output
  have begin :
      StateTransition.EvalsToInTime
        machine.step
        (cfg (.inl .beginFrame) none input
          boundReverse [] [] result.reverse
          output [] [])
        (some
          (cfg (.inl .emitFrame) none input
            boundReverse [] [] result.reverse
            (true :: false :: output) [] []))
        1 :=
    evalsToInTime_one machine.step
      (step_beginFrame none input
        boundReverse result.reverse output)
  have emit :=
    emitFrame_evalsInTime none result.reverse
      input boundReverse (true :: false :: output)
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step (result.length + 1) 1
      (cfg (.inl .collect) buffer input
        boundReverse [] [] [] output [] result)
      (cfg (.inl .beginFrame) none input
        boundReverse [] [] result.reverse
        output [] [])
      (some
        (cfg (.inl .emitFrame) none input
          boundReverse [] [] result.reverse
          (true :: false :: output) [] []))
      (by simpa using collect) begin
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      ((result.length + 1) + 1)
      (result.reverse.length + 1)
      (cfg (.inl .collect) buffer input
        boundReverse [] [] [] output [] result)
      (cfg (.inl .emitFrame) none input
        boundReverse [] [] result.reverse
        (true :: false :: output) [] [])
      (some
        (cfg (.inl .listToken) none input
          boundReverse [] [] []
          (framedListPayload result ++
            true :: false :: output)
          [] []))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstTwo)
      (by simpa using emit)
  simpa [framedListElement,
    bitstringEncoding_encode,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

/-- Word emitted by one attachment-reflection invocation. -/
def reflectedEntry
    (boundary entry : List Bool) : List Bool :=
  TM2BinaryAttachmentReflection.attachmentReflectionWords
    (boundary, entry)

/-- Exact cost of consuming, transforming, and framing one attachment. -/
def entryTime
    (boundary entry : List Bool) : ℕ :=
  (TM2FramedList.payloadFrame entry).length +
    ((entry.length + 1) + 1 +
      (boundary.length + 1) +
      (boundary.length + 1)) +
    TM2BinaryAttachmentReflection.attachmentTime
      boundary entry +
    ((reflectedEntry boundary entry).length + 1) +
    1 +
    ((reflectedEntry boundary entry).length + 1)

/-- One complete framed attachment is consumed and its transformed frame is
prepended to output. -/
def entry_evalsInTime
    (buffer : OuterState)
    (boundary entry remaining output :
      List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .listToken) buffer
        (TM2FramedList.payloadFrame entry ++ remaining)
        boundary.reverse [] [] [] output [] [])
      (some
        (cfg (.inl .listToken) none remaining
          boundary.reverse [] [] []
          (framedListElement bitstringEncoding
              (reflectedEntry boundary entry) ++
            output)
          [] []))
      (entryTime boundary entry) := by
  have scan :=
    scanEntry_evalsInTime buffer entry
      remaining boundary.reverse [] output
  have prepare :=
    prepareCall_evalsInTime (some false)
      boundary entry remaining output
  have invoke :=
    invoke_evalsInTime boundary entry
      remaining output
  have frame :=
    frameResult_evalsInTime none
      (reflectedEntry boundary entry)
      remaining boundary.reverse output
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (TM2FramedList.payloadFrame entry).length
      ((entry.length + 1) + 1 +
        (boundary.length + 1) +
        (boundary.length + 1))
      (cfg (.inl .listToken) buffer
        (TM2FramedList.payloadFrame entry ++ remaining)
        boundary.reverse [] [] [] output [] [])
      (cfg (.inl .moveEntry) (some false)
        remaining boundary.reverse []
        entry.reverse [] output [] [])
      (some
        (cfg (.inr inner.main) none remaining
          boundary.reverse [] [] [] output
          (productFirstFrame boundary ++ entry) []))
      (by simpa using scan)
      prepare
  have firstThree :=
    StateTransition.EvalsToInTime.trans
      machine.step
      ((TM2FramedList.payloadFrame entry).length +
        ((entry.length + 1) + 1 +
          (boundary.length + 1) +
          (boundary.length + 1)))
      (TM2BinaryAttachmentReflection.attachmentTime
        boundary entry)
      (cfg (.inl .listToken) buffer
        (TM2FramedList.payloadFrame entry ++ remaining)
        boundary.reverse [] [] [] output [] [])
      (cfg (.inr inner.main) none remaining
        boundary.reverse [] [] [] output
        (productFirstFrame boundary ++ entry) [])
      (some
        (cfg (.inl .collect) none remaining
          boundary.reverse [] [] [] output []
          (reflectedEntry boundary entry)))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstTwo)
      (by simpa [reflectedEntry] using invoke)
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      ((TM2FramedList.payloadFrame entry).length +
        ((entry.length + 1) + 1 +
          (boundary.length + 1) +
          (boundary.length + 1)) +
        TM2BinaryAttachmentReflection.attachmentTime
          boundary entry)
      (((reflectedEntry boundary entry).length + 1) +
        1 +
        ((reflectedEntry boundary entry).length + 1))
      (cfg (.inl .listToken) buffer
        (TM2FramedList.payloadFrame entry ++ remaining)
        boundary.reverse [] [] [] output [] [])
      (cfg (.inl .collect) none remaining
        boundary.reverse [] [] [] output []
        (reflectedEntry boundary entry))
      (some
        (cfg (.inl .listToken) none remaining
          boundary.reverse [] [] []
          (framedListElement bitstringEncoding
              (reflectedEntry boundary entry) ++
            output)
          [] []))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstThree)
      frame
  simpa [entryTime,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

/-! ## Recursive row run -/

/-- Semantic first-phase output: map the one-entry operation and reverse
the row. -/
def reverseMappedRowWords
    (words :
      List Bool × List (List Bool)) :
    List (List Bool) :=
  (words.2.map fun entry =>
    reflectedEntry words.1 entry).reverse

/-- Exact caller cost before the final list token. -/
def rowScanTime
    (boundary : List Bool) :
    List (List Bool) → ℕ
  | [] => 0
  | entry :: entries =>
      rowScanTime boundary entries +
        entryTime boundary entry

/-- The scanner preserves its incoming buffer only when the row is empty.
Every consumed frame leaves the buffer empty.  Naming this small state fact
keeps the exact run valid without hiding the empty-row branch. -/
def rowFinalBuffer
    (buffer : OuterState) :
    List (List Bool) → OuterState
  | [] => buffer
  | _ :: _ => none

@[simp]
theorem rowFinalBuffer_none
    (entries : List (List Bool)) :
    rowFinalBuffer none entries = none := by
  cases entries <;> rfl

/-- Recursively transform every canonical frame, leaving the final `11`
token for the explicit finishing phase. -/
def scanRow_evalsInTime
    (buffer : OuterState)
    (boundary : List Bool)
    (entries : List (List Bool))
    (output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .listToken) buffer
        (framedListBody bitstringEncoding entries ++
          [true, true])
        boundary.reverse [] [] [] output [] [])
      (some
        (cfg (.inl .listToken)
          (rowFinalBuffer buffer entries) [true, true]
          boundary.reverse [] [] []
          (framedListBody bitstringEncoding
              (reverseMappedRowWords
                (boundary, entries)) ++
            output)
          [] []))
      (rowScanTime boundary entries) := by
  induction entries generalizing buffer output with
  | nil =>
      simpa [rowScanTime,
        rowFinalBuffer, reverseMappedRowWords] using
        (StateTransition.EvalsToInTime.refl
          machine.step
          (cfg (.inl .listToken) buffer
            [true, true]
            boundary.reverse [] [] [] output [] []))
  | cons entry entries induction =>
      have first :=
        entry_evalsInTime buffer boundary entry
          (framedListBody bitstringEncoding entries ++
            [true, true])
          output
      have tail :=
        induction none
          (framedListElement bitstringEncoding
              (reflectedEntry boundary entry) ++
            output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step
          (entryTime boundary entry)
          (rowScanTime boundary entries)
          (cfg (.inl .listToken) buffer
            (framedListBody bitstringEncoding
                (entry :: entries) ++ [true, true])
            boundary.reverse [] [] [] output [] [])
          (cfg (.inl .listToken) none
            (framedListBody bitstringEncoding entries ++
              [true, true])
            boundary.reverse [] [] []
            (framedListElement bitstringEncoding
                (reflectedEntry boundary entry) ++
              output)
            [] [])
          (some
            (cfg (.inl .listToken) none [true, true]
              boundary.reverse [] [] []
              (framedListBody bitstringEncoding
                  (reverseMappedRowWords
                    (boundary, entries)) ++
                framedListElement bitstringEncoding
                  (reflectedEntry boundary entry) ++
                output)
              [] []))
          (by
            simpa [TM2FramedList.payloadFrame,
              framedListElement,
              bitstringEncoding_encode,
              List.append_assoc] using first)
          (by
            simpa [List.append_assoc] using tail)
      convert complete using 1
      · simp [rowFinalBuffer,
          reverseMappedRowWords,
          framedListBody_append,
          List.append_assoc]
      · simp [rowScanTime,
          Nat.add_comm]

/-- Discard the resident shared boundary word at the final public halt. -/
def dropBound_evalsInTime
    (buffer : OuterState)
    (stored output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .dropBound) buffer []
        stored [] [] [] output [] [])
      (some (Turing.haltList machine output))
      (stored.length + 1) := by
  induction stored generalizing buffer with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_dropBound_nil buffer output))
  | cons bit stored induction =>
      have firstStep :
          StateTransition.EvalsToInTime
            machine.step
            (cfg (.inl .dropBound) buffer []
              (bit :: stored) [] [] [] output [] [])
            (some
              (cfg (.inl .dropBound) (some bit) []
                stored [] [] [] output [] []))
            1 :=
        evalsToInTime_one machine.step
          (step_dropBound_cons buffer bit
            stored output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          (cfg (.inl .dropBound) buffer []
            (bit :: stored) [] [] [] output [] [])
          (cfg (.inl .dropBound) (some bit) []
            stored [] [] [] output [] [])
          (some (Turing.haltList machine output))
          firstStep (induction (some bit))
      simpa using complete

/-- Consume the final `11` token and discard the shared word. -/
def finishRow_evalsInTime
    (buffer : OuterState)
    (boundary output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .listToken) buffer [true, true]
        boundary.reverse [] [] [] output [] [])
      (some (Turing.haltList machine output))
      (boundary.length + 3) := by
  have token :
      StateTransition.EvalsToInTime
        machine.step
        (cfg (.inl .listToken) buffer [true, true]
          boundary.reverse [] [] [] output [] [])
        (some
          (cfg (.inl .listControl) (some true) [true]
            boundary.reverse [] [] [] output [] []))
        1 :=
    evalsToInTime_one machine.step
      (step_listToken_control buffer true []
        boundary.reverse [] [] [] output [] [])
  have control :
      StateTransition.EvalsToInTime
        machine.step
        (cfg (.inl .listControl) (some true) [true]
          boundary.reverse [] [] [] output [] [])
        (some
          (cfg (.inl .dropBound) (some true) []
            boundary.reverse [] [] [] output [] []))
        1 :=
    evalsToInTime_one machine.step
      (step_listControl_finish
        (some true) boundary.reverse output)
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step 1 1
      (cfg (.inl .listToken) buffer [true, true]
        boundary.reverse [] [] [] output [] [])
      (cfg (.inl .listControl) (some true) [true]
        boundary.reverse [] [] [] output [] [])
      (some
        (cfg (.inl .dropBound) (some true) []
          boundary.reverse [] [] [] output [] []))
      token control
  have dropped :=
    dropBound_evalsInTime
      (some true) boundary.reverse output
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step 2
      (boundary.reverse.length + 1)
      (cfg (.inl .listToken) buffer [true, true]
        boundary.reverse [] [] [] output [] [])
      (cfg (.inl .dropBound) (some true) []
        boundary.reverse [] [] [] output [] [])
      (some (Turing.haltList machine output))
      (by simpa using firstTwo)
      dropped
  simpa [Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

/-! ## Complete reverse-mapped-row run -/

/-- Exact total cost of the first row phase. -/
def reverseRowTime
    (boundary : List Bool)
    (entries : List (List Bool)) : ℕ :=
  1 + (2 * boundary.length + 1) +
    rowScanTime boundary entries +
    (boundary.length + 3)

/-- Complete exact run under the product of one raw word and one canonical
framed raw-word list. -/
def reverseMappedRowWords_evalsInTime
    (boundary : List Bool)
    (entries : List (List Bool)) :
    StateTransition.EvalsToInTime
      machine.step
      (Turing.initList machine
        ((prodBitEncoding bitstringEncoding
            (listBitEncoding bitstringEncoding)).encode
          (boundary, entries)))
      (some
        (Turing.haltList machine
          ((listBitEncoding bitstringEncoding).encode
            (reverseMappedRowWords
              (boundary, entries)))))
      (reverseRowTime boundary entries) := by
  rw [initList_eq_cfg]
  have initialise :
      StateTransition.EvalsToInTime
        machine.step
        (cfg (.inl .initialise) none
          (productFirstFrame boundary ++
            (listBitEncoding bitstringEncoding).encode
              entries)
          [] [] [] [] [] [] [])
        (some
          (cfg (.inl .firstToken) none
            (productFirstFrame boundary ++
              (listBitEncoding bitstringEncoding).encode
                entries)
            [] [] [] [] [true, true] [] []))
        1 :=
    evalsToInTime_one machine.step
      (step_initialise
        (productFirstFrame boundary ++
          (listBitEncoding bitstringEncoding).encode
            entries))
  have firstScan :=
    scanFirst_evalsInTime none boundary
      ((listBitEncoding bitstringEncoding).encode
        entries)
      [] [true, true]
  have rowScan :=
    scanRow_evalsInTime (some true)
      boundary entries [true, true]
  have finish :=
    finishRow_evalsInTime
      (rowFinalBuffer (some true) entries) boundary
      ((listBitEncoding bitstringEncoding).encode
        (reverseMappedRowWords
          (boundary, entries)))
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step 1 (2 * boundary.length + 1)
      (cfg (.inl .initialise) none
        (productFirstFrame boundary ++
          (listBitEncoding bitstringEncoding).encode
            entries)
        [] [] [] [] [] [] [])
      (cfg (.inl .firstToken) none
        (productFirstFrame boundary ++
          (listBitEncoding bitstringEncoding).encode
            entries)
        [] [] [] [] [true, true] [] [])
      (some
        (cfg (.inl .listToken) (some true)
          ((listBitEncoding bitstringEncoding).encode
            entries)
          boundary.reverse [] [] []
          [true, true] [] []))
      initialise
      (by simpa using firstScan)
  have firstThree :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (1 + (2 * boundary.length + 1))
      (rowScanTime boundary entries)
      (cfg (.inl .initialise) none
        (productFirstFrame boundary ++
          (listBitEncoding bitstringEncoding).encode
            entries)
        [] [] [] [] [] [] [])
      (cfg (.inl .listToken) (some true)
        ((listBitEncoding bitstringEncoding).encode entries)
        boundary.reverse [] [] [] [true, true] [] [])
      (some
        (cfg (.inl .listToken)
          (rowFinalBuffer (some true) entries)
          [true, true]
          boundary.reverse [] [] []
          ((listBitEncoding bitstringEncoding).encode
            (reverseMappedRowWords
              (boundary, entries)))
          [] []))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstTwo)
      (by
        simpa [listBitEncoding_encode_eq_body]
          using rowScan)
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (1 + (2 * boundary.length + 1) +
        rowScanTime boundary entries)
      (boundary.length + 3)
      (cfg (.inl .initialise) none
        (productFirstFrame boundary ++
          (listBitEncoding bitstringEncoding).encode
            entries)
        [] [] [] [] [] [] [])
      (cfg (.inl .listToken)
        (rowFinalBuffer (some true) entries)
        [true, true]
        boundary.reverse [] [] []
        ((listBitEncoding bitstringEncoding).encode
          (reverseMappedRowWords
            (boundary, entries)))
        [] [])
      (some
        (Turing.haltList machine
          ((listBitEncoding bitstringEncoding).encode
            (reverseMappedRowWords
              (boundary, entries)))))
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstThree)
      finish
  simpa [prodBitEncoding_encode,
    bitstringEncoding_encode,
    listBitEncoding_encode_eq_body,
    reverseRowTime,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

/-! ## Quadratic bounds and standard endpoint -/

/-- Public input encoding for a shared-bound raw attachment row. -/
abbrev inputEncoding :
    BitEncoding (List Bool × List (List Bool)) :=
  prodBitEncoding bitstringEncoding
    (listBitEncoding bitstringEncoding)

/-- Public output encoding for a raw attachment row. -/
abbrev outputEncoding :
    BitEncoding (List (List Bool)) :=
  listBitEncoding bitstringEncoding

/-- One complete row element costs at most nine times one more than the
encoded boundary/entry pair. -/
theorem entryTime_le_pairSize
    (boundary entry : List Bool) :
    entryTime boundary entry ≤
      9 *
        ((prodBitEncoding
            bitstringEncoding bitstringEncoding).size
          (boundary, entry) + 1) := by
  have htime :=
    TM2BinaryAttachmentReflection.attachmentTime_le
      boundary entry
  have hsize :=
    TM2BinaryAttachmentReflection.attachmentReflectionWords_size_le
      (boundary, entry)
  simp only [entryTime,
    TM2FramedList.payloadFrame_length,
    reflectedEntry,
    prodBitEncoding_size,
    bitstringEncoding_size] at htime hsize ⊢
  omega

/-- Every boundary/entry pair used by the row traversal fits inside the
complete shared-bound row input. -/
theorem entryPairSize_le_inputSize
    (boundary : List Bool)
    {entry : List Bool}
    {entries : List (List Bool)}
    (hentry : entry ∈ entries) :
    (prodBitEncoding
        bitstringEncoding bitstringEncoding).size
        (boundary, entry) ≤
      inputEncoding.size (boundary, entries) := by
  have helement :=
    elementSize_le_listBitEncodingSize
      bitstringEncoding hentry
  simp only [prodBitEncoding_size] at helement ⊢
  omega

/-- The row length is bounded by the complete shared-bound input. -/
theorem rowLength_le_inputSize
    (boundary : List Bool)
    (entries : List (List Bool)) :
    entries.length ≤
      inputEncoding.size (boundary, entries) := by
  have hlength :=
    length_le_listBitEncodingSize
      bitstringEncoding entries
  simp only [prodBitEncoding_size] at ⊢
  omega

/-- The stored boundary length is bounded by the complete shared-bound
input. -/
theorem boundaryLength_le_inputSize
    (boundary : List Bool)
    (entries : List (List Bool)) :
    boundary.length ≤
      inputEncoding.size (boundary, entries) := by
  simp [inputEncoding, prodBitEncoding_size,
    bitstringEncoding_size]
  omega

/-- Parameterised aggregation lemma for the recursive row cost. -/
theorem rowScanTime_le_of_pairSize
    (boundary : List Bool)
    (entries : List (List Bool))
    (bound : ℕ)
    (hbound :
      ∀ entry ∈ entries,
        (prodBitEncoding
            bitstringEncoding bitstringEncoding).size
            (boundary, entry) ≤ bound) :
    rowScanTime boundary entries ≤
      entries.length * (9 * (bound + 1)) := by
  induction entries with
  | nil =>
      simp [rowScanTime]
  | cons entry entries induction =>
      have hentry :=
        entryTime_le_pairSize boundary entry
      have hpair :
          (prodBitEncoding
              bitstringEncoding bitstringEncoding).size
              (boundary, entry) ≤ bound :=
        hbound entry (by simp)
      have hentryBound :
          entryTime boundary entry ≤
            9 * (bound + 1) :=
        hentry.trans
          (Nat.mul_le_mul_left 9
            (Nat.add_le_add_right hpair 1))
      have htail :=
        induction (fun value hvalue =>
          hbound value (by simp [hvalue]))
      simp only [rowScanTime, List.length_cons]
      calc
        rowScanTime boundary entries +
              entryTime boundary entry
            ≤
          entries.length * (9 * (bound + 1)) +
            9 * (bound + 1) :=
          Nat.add_le_add htail hentryBound
        _ =
          (entries.length + 1) *
            (9 * (bound + 1)) := by
          rw [Nat.add_mul, one_mul]
        _ =
          entries.length.succ *
            (9 * (bound + 1)) := by
          rfl

/-- The recursive row scan has a quadratic bound in the single public input
length. -/
theorem rowScanTime_le
    (boundary : List Bool)
    (entries : List (List Bool)) :
    rowScanTime boundary entries ≤
      9 * inputEncoding.size (boundary, entries) *
        (inputEncoding.size (boundary, entries) + 1) := by
  let inputSize :=
    inputEncoding.size (boundary, entries)
  have hscan :=
    rowScanTime_le_of_pairSize
      boundary entries inputSize
      (fun _ hentry =>
        entryPairSize_le_inputSize
          boundary hentry)
  have hlength :=
    rowLength_le_inputSize boundary entries
  calc
    rowScanTime boundary entries
        ≤ entries.length * (9 * (inputSize + 1)) :=
      hscan
    _ ≤ inputSize * (9 * (inputSize + 1)) :=
      Nat.mul_le_mul_right
        (9 * (inputSize + 1)) hlength
    _ =
        9 * inputSize * (inputSize + 1) := by
      ac_rfl

/-- The complete first phase fits the explicit quadratic bound
`14 (X + 1)^2`. -/
theorem reverseRowTime_le
    (boundary : List Bool)
    (entries : List (List Bool)) :
    reverseRowTime boundary entries ≤
      14 *
        (inputEncoding.size (boundary, entries) + 1) ^ 2 := by
  let inputSize :=
    inputEncoding.size (boundary, entries)
  have hscan :=
    rowScanTime_le boundary entries
  have hboundary :=
    boundaryLength_le_inputSize boundary entries
  change
    rowScanTime boundary entries ≤
      9 * inputSize * (inputSize + 1) at hscan
  change boundary.length ≤ inputSize at hboundary
  have hoverhead :
      1 + (2 * boundary.length + 1) +
          rowScanTime boundary entries +
          (boundary.length + 3) ≤
        9 * inputSize * (inputSize + 1) +
          5 * (inputSize + 1) := by
    omega
  have hinputStep :
      inputSize ≤ inputSize + 1 :=
    Nat.le_succ inputSize
  have hscanSquare :
      9 * inputSize * (inputSize + 1) ≤
        9 * (inputSize + 1) * (inputSize + 1) :=
    Nat.mul_le_mul_right (inputSize + 1)
      (Nat.mul_le_mul_left 9 hinputStep)
  have hone :
      1 ≤ inputSize + 1 := by
    omega
  have hlinearSquare :
      5 * (inputSize + 1) ≤
        5 * (inputSize + 1) * (inputSize + 1) := by
    calc
      5 * (inputSize + 1)
          = (5 * (inputSize + 1)) * 1 := by
            simp
      _ ≤
          (5 * (inputSize + 1)) *
            (inputSize + 1) :=
        Nat.mul_le_mul_left
          (5 * (inputSize + 1)) hone
  have combined :=
    Nat.add_le_add hscanSquare hlinearSquare
  have hsquare :
      9 * inputSize * (inputSize + 1) +
          5 * (inputSize + 1) ≤
        14 * (inputSize + 1) ^ 2 := by
    calc
      9 * inputSize * (inputSize + 1) +
            5 * (inputSize + 1)
          ≤
        9 * (inputSize + 1) * (inputSize + 1) +
          5 * (inputSize + 1) * (inputSize + 1) :=
        combined
      _ = 14 * (inputSize + 1) ^ 2 := by
        simp [pow_two, ← Nat.add_mul,
          Nat.mul_assoc]
  exact hoverhead.trans hsquare

/-- Every transformed entry occurring in the output fits inside the complete
shared-bound input. -/
theorem reflectedEntry_size_le_inputSize
    (boundary : List Bool)
    {entry : List Bool}
    {entries : List (List Bool)}
    (hentry : entry ∈ entries) :
    bitstringEncoding.size
        (reflectedEntry boundary entry) ≤
      inputEncoding.size (boundary, entries) := by
  have hresult :=
    TM2BinaryAttachmentReflection.attachmentReflectionWords_size_le
      (boundary, entry)
  exact hresult.trans
    (entryPairSize_le_inputSize boundary hentry)

/-- The reversed mapped row has a quadratic representation-size bound.  The
quadratic term accounts for re-emitting the shared boundary contribution in
each independently transformed entry. -/
theorem reverseMappedRowWords_size_le
    (boundary : List Bool)
    (entries : List (List Bool)) :
    outputEncoding.size
        (reverseMappedRowWords (boundary, entries)) ≤
      2 *
        (inputEncoding.size (boundary, entries) + 1) ^ 2 := by
  let inputSize :=
    inputEncoding.size (boundary, entries)
  have helements :
      ∀ value ∈
          reverseMappedRowWords (boundary, entries),
        bitstringEncoding.size value ≤ inputSize := by
    intro value hvalue
    have hmap :
        value ∈
          entries.map
            (fun entry =>
              reflectedEntry boundary entry) := by
      simpa [reverseMappedRowWords] using hvalue
    rcases List.mem_map.mp hmap with
      ⟨entry, hentry, rfl⟩
    exact
      reflectedEntry_size_le_inputSize
        boundary hentry
  have hlist :=
    listBitEncoding_size_le
      bitstringEncoding
      (reverseMappedRowWords (boundary, entries))
      inputSize helements
  have hlength :=
    rowLength_le_inputSize boundary entries
  change entries.length ≤ inputSize at hlength
  have hproduct :=
    Nat.mul_le_mul_right (inputSize + 1) hlength
  have hone :
      1 ≤ inputSize + 1 := by
    omega
  have hcore :
      entries.length * (inputSize + 1) + 1 ≤
        (inputSize + 1) ^ 2 := by
    calc
      entries.length * (inputSize + 1) + 1
          ≤
        inputSize * (inputSize + 1) +
          (inputSize + 1) :=
        Nat.add_le_add hproduct hone
      _ = (inputSize + 1) ^ 2 := by
        simp [pow_two, Nat.add_mul]
  have hlengthOutput :
      (reverseMappedRowWords
        (boundary, entries)).length =
          entries.length := by
    simp [reverseMappedRowWords]
  rw [hlengthOutput] at hlist
  exact hlist.trans
    (Nat.mul_le_mul_left 2 hcore)

/-- Raw reverse-mapped row transformation has polynomial output size. -/
theorem reverseMappedRowWords_polynomialOutputSize :
    PolynomialOutputSize
      inputEncoding outputEncoding
      reverseMappedRowWords := by
  refine ⟨2, 2, ?_⟩
  intro words
  rcases words with ⟨boundary, entries⟩
  exact
    reverseMappedRowWords_size_le
      boundary entries

/-- Explicit standard-machine witness for the first shared-bound row
phase. -/
noncomputable def reverseMappedRowWordsPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      inputEncoding.encode
      outputEncoding.encode
      reverseMappedRowWords where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := monomialMajorant 14 2
  outputsFun words := by
    rcases words with ⟨boundary, entries⟩
    unfold Turing.TM2OutputsInTime
    have run :=
      EvalsToInTime.mono
        (secondBound :=
          Polynomial.eval
            (inputEncoding.encode
              (boundary, entries)).length
            (monomialMajorant 14 2))
        (reverseMappedRowWords_evalsInTime
          boundary entries)
        (by
          simpa [BitEncoding.size] using
            reverseRowTime_le boundary entries)
    convert run using 1 <;> simp

/-- The first shared-bound row phase reaches Undec.Core.Holant's standard
polynomial-time endpoint. -/
theorem reverseMappedRowWords_polytime :
    PolytimeComputable
      inputEncoding outputEncoding
      reverseMappedRowWords :=
  ⟨reverseMappedRowWordsPolytimeWitness⟩

end Undec.Core.Holant.Complexity.TM2BinaryAttachmentRow
