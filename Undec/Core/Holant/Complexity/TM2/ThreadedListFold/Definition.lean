module

public import Undec.Core.Holant.Complexity.BitModel
public import Undec.Core.Holant.Complexity.TM2.Subroutine
public import Undec.Core.Holant.Complexity.TM2.ThreadedListFold.Semantics

/-!
# Finite host for threaded framed-list folds

This module defines the finite standard machine which threads the output of
one independently audited client program into its next invocation.

The public input is a product of an encoded initial state and a framed list.
For each entry the host constructs the client's exact product input,
consumes the old state, invokes the client as a returning subroutine, and
stores the returned word as the new state.  At the list terminator it emits
the final state without adding any wrapper.

Only syntax and configuration vocabulary live here.  Local transitions,
exact runs, polynomial bounds, and the standard endpoint are split into
subsequent modules.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2ThreadedListFold

open Turing

noncomputable section

variable {State Entry : Type}
variable {stateEncoding : BitEncoding State}
variable {entryEncoding : BitEncoding Entry}
variable {step : State × Entry → State}

/-- Standard witness type accepted for one state/entry update. -/
abbrev StepWitness
    (stateEncoding : BitEncoding State)
    (entryEncoding : BitEncoding Entry)
    (step : State × Entry → State) :=
  Turing.TM2ComputableInPolyTime
    (stepInputEncoding stateEncoding
      entryEncoding).encode
    stateEncoding.encode
    step

/-- Independently audited client machine embedded by the fold host. -/
abbrev inner
    (witness :
      StepWitness stateEncoding entryEncoding step) :
    Turing.FinTM2 :=
  witness.tm

/-- Caller-owned Boolean stacks. -/
inductive OuterStack
  | input
  | stateReverse
  | entryReverse
  | output
  deriving DecidableEq

instance : Fintype OuterStack where
  elems :=
    {.input, .stateReverse, .entryReverse, .output}
  complete stack := by
    cases stack <;> simp

/-- Caller phases around one client invocation. -/
inductive OuterLabel
  | firstToken
  | firstPayload
  | listToken
  | listPayload
  | listControl
  | moveEntry
  | pushDelimiter
  | buildState
  | collect
  | emitState
  deriving DecidableEq

instance : Fintype OuterLabel where
  elems :=
    {.firstToken, .firstPayload,
      .listToken, .listPayload, .listControl,
      .moveEntry, .pushDelimiter, .buildState,
      .collect, .emitState}
  complete label := by
    cases label <;> simp

/-- Every caller-owned stack stores Boolean symbols. -/
abbrev outerAlphabet (_ : OuterStack) : Type :=
  Bool

/-- Caller finite control buffers one popped external Boolean. -/
abbrev OuterState :=
  Option Bool

/-- Complete caller/subroutine stack layout. -/
abbrev Stack
    (witness :
      StepWitness stateEncoding entryEncoding step) :=
  TM2Subroutine.Stack (inner witness) OuterStack

/-- Complete caller/subroutine stack alphabets. -/
abbrev StackAlphabet
    (witness :
      StepWitness stateEncoding entryEncoding step) :=
  TM2Subroutine.StackAlphabet
    (inner witness) outerAlphabet

/-- Complete caller/subroutine label layout. -/
abbrev Label
    (witness :
      StepWitness stateEncoding entryEncoding step) :=
  TM2Subroutine.Label (inner witness) OuterLabel

/-- Complete caller/subroutine finite state. -/
abbrev MachineState
    (witness :
      StepWitness stateEncoding entryEncoding step) :=
  TM2Subroutine.State (inner witness) OuterState

/-- Store one caller Boolean without disturbing the client finite state. -/
def storeOuter
    (witness :
      StepWitness stateEncoding entryEncoding step)
    (state : MachineState witness)
    (value : Option Bool) :
    MachineState witness :=
  (value, state.2)

/-- Translate one client-output symbol to an external Boolean. -/
def storeInnerOutput
    (witness :
      StepWitness stateEncoding entryEncoding step)
    (state : MachineState witness)
    (value :
      Option
        ((inner witness).Γ
          (inner witness).k₁)) :
    MachineState witness :=
  (value.map witness.outputAlphabet, state.2)

/-- Reset both finite controls at the public halt. -/
def resetState
    (witness :
      StepWitness stateEncoding entryEncoding step)
    (_ : MachineState witness) :
    MachineState witness :=
  (none, (inner witness).initialState)

/-- Caller program around the returning client subroutine. -/
def outerProgram
    (witness :
      StepWitness stateEncoding entryEncoding step) :
    OuterLabel →
      Turing.TM2.Stmt
        (StackAlphabet witness)
        (Label witness)
        (MachineState witness)
  | .firstToken =>
      .pop (.inl .input) (storeOuter witness)
        (.branch (fun state => state.1.isSome)
          (.branch (fun state => state.1.getD false)
            (.goto fun _ => .inl .listToken)
            (.goto fun _ => .inl .firstPayload))
          .halt)
  | .firstPayload =>
      .pop (.inl .input) (storeOuter witness)
        (.branch (fun state => state.1.isSome)
          (.push (.inl .stateReverse)
            (fun state => state.1.getD false)
            (.goto fun _ => .inl .firstToken))
          .halt)
  | .listToken =>
      .pop (.inl .input) (storeOuter witness)
        (.branch (fun state => state.1.isSome)
          (.branch (fun state => state.1.getD false)
            (.goto fun _ => .inl .listControl)
            (.goto fun _ => .inl .listPayload))
          .halt)
  | .listPayload =>
      .pop (.inl .input) (storeOuter witness)
        (.branch (fun state => state.1.isSome)
          (.push (.inl .entryReverse)
            (fun state => state.1.getD false)
            (.goto fun _ => .inl .listToken))
          .halt)
  | .listControl =>
      .pop (.inl .input) (storeOuter witness)
        (.branch (fun state => state.1.isSome)
          (.branch (fun state => state.1.getD false)
            (.goto fun _ => .inl .emitState)
            (.goto fun _ => .inl .moveEntry))
          .halt)
  | .moveEntry =>
      .pop (.inl .entryReverse) (storeOuter witness)
        (.branch (fun state => state.1.isSome)
          (.push (.inr (inner witness).k₀)
            (fun state =>
              witness.inputAlphabet.invFun
                (state.1.getD false))
            (.goto fun _ => .inl .moveEntry))
          (.goto fun _ => .inl .pushDelimiter))
  | .pushDelimiter =>
      .push (.inr (inner witness).k₀)
        (fun _ =>
          witness.inputAlphabet.invFun true)
        (.goto fun _ => .inl .buildState)
  | .buildState =>
      .pop (.inl .stateReverse)
        (storeOuter witness)
        (.branch (fun state => state.1.isSome)
          (.push (.inr (inner witness).k₀)
            (fun state =>
              witness.inputAlphabet.invFun
                (state.1.getD false))
            (.push (.inr (inner witness).k₀)
              (fun _ =>
                witness.inputAlphabet.invFun false)
              (.goto fun _ => .inl .buildState)))
          (.load
            (fun state =>
              (state.1,
                (inner witness).initialState))
            (.goto fun _ =>
              .inr (inner witness).main)))
  | .collect =>
      .pop (.inr (inner witness).k₁)
        (storeInnerOutput witness)
        (.branch (fun state => state.1.isSome)
          (.push (.inl .stateReverse)
            (fun state => state.1.getD false)
            (.goto fun _ => .inl .collect))
          (.goto fun _ => .inl .listToken))
  | .emitState =>
      .pop (.inl .stateReverse)
        (storeOuter witness)
        (.branch (fun state => state.1.isSome)
          (.push (.inl .output)
            (fun state => state.1.getD false)
            (.goto fun _ => .inl .emitState))
          (.load (resetState witness) .halt))

/-- Complete generic fold host with the client embedded as a returning
subroutine. -/
abbrev machine
    (witness :
      StepWitness stateEncoding entryEncoding step) :
    Turing.FinTM2 := by
  letI : DecidableEq (inner witness).K :=
    (inner witness).kDecidableEq
  letI : Fintype (inner witness).K :=
    (inner witness).kFin
  letI : Fintype (inner witness).Λ :=
    (inner witness).ΛFin
  letI : Fintype (inner witness).σ :=
    (inner witness).σFin
  exact
    { K := Stack witness
      k₀ := .inl .input
      k₁ := .inl .output
      Γ := StackAlphabet witness
      Λ := Label witness
      main := .inl .firstToken
      σ := MachineState witness
      initialState :=
        (none, (inner witness).initialState)
      m :=
        TM2Subroutine.program
          (inner witness) outerAlphabet .collect
          (outerProgram witness) }

/-- Complete caller-owned stack family. -/
def callerStacks
    (input stateReverse entryReverse output :
      List Bool) :
    OuterStack → List Bool
  | .input => input
  | .stateReverse => stateReverse
  | .entryReverse => entryReverse
  | .output => output

/-- Empty complete client-machine stack family. -/
def emptyInnerStacks
    (witness :
      StepWitness stateEncoding entryEncoding step) :
    ∀ stack : (inner witness).K,
      List ((inner witness).Γ stack) :=
  fun _ => []

/-- Client input symbols corresponding to an external Boolean word. -/
def inputSymbols
    (witness :
      StepWitness stateEncoding entryEncoding step)
    (bits : List Bool) :
    List ((inner witness).Γ (inner witness).k₀) :=
  bits.map witness.inputAlphabet.symm

/-- Client output symbols corresponding to an external Boolean word. -/
def outputSymbols
    (witness :
      StepWitness stateEncoding entryEncoding step)
    (bits : List Bool) :
    List ((inner witness).Γ (inner witness).k₁) :=
  bits.map witness.outputAlphabet.symm

/-- Client stack family with only its input stack populated. -/
def initInnerStacks
    (witness :
      StepWitness stateEncoding entryEncoding step)
    (bits : List Bool) :
    ∀ stack : (inner witness).K,
      List ((inner witness).Γ stack) :=
  (Turing.initList
    (inner witness)
    (inputSymbols witness bits)).stk

/-- Client stack family in its declared successful halt layout. -/
def haltInnerStacks
    (witness :
      StepWitness stateEncoding entryEncoding step)
    (bits : List Bool) :
    ∀ stack : (inner witness).K,
      List ((inner witness).Γ stack) :=
  (Turing.haltList
    (inner witness)
    (outputSymbols witness bits)).stk

/-- Complete stack family with caller and client stacks explicit. -/
@[simp]
def foldStacks
    (witness :
      StepWitness stateEncoding entryEncoding step)
    (input stateReverse entryReverse output :
      List Bool)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    ∀ stack : Stack witness,
      List ((StackAlphabet witness) stack)
  | .inl .input => input
  | .inl .stateReverse => stateReverse
  | .inl .entryReverse => entryReverse
  | .inl .output => output
  | .inr stack => innerStacks stack

/-- The caller-visible invariant is exactly the generic returning-subroutine
stack layout. -/
theorem foldStacks_eq_liftStacks
    (witness :
      StepWitness stateEncoding entryEncoding step)
    (input stateReverse entryReverse output :
      List Bool)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    foldStacks witness input stateReverse
        entryReverse output innerStacks =
      TM2Subroutine.liftStacks
        (inner witness) outerAlphabet
        (callerStacks input stateReverse
          entryReverse output)
        innerStacks := by
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;> rfl
  | inr stack =>
      rfl

/-- Expose every caller and client component in one machine configuration. -/
def cfg
    (witness :
      StepWitness stateEncoding entryEncoding step)
    (label : Label witness)
    (buffer : OuterState)
    (input stateReverse entryReverse output :
      List Bool)
    (innerState : (inner witness).σ)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    (machine witness).Cfg where
  l := some label
  var := (buffer, innerState)
  stk :=
    foldStacks witness input stateReverse
      entryReverse output innerStacks

end

end Undec.Core.Holant.Complexity.TM2ThreadedListFold
