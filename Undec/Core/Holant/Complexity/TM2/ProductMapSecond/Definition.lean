module

public import Undec.Core.Holant.Complexity.TM2.ProductMapSecond.Semantics
public import Undec.Core.Holant.Complexity.TM2.Subroutine

/-!
# Generic retained-context product host

The client supplies a standard Boolean-input, Boolean-output polynomial
time machine for `Input → Output`.  The host parses

```text
Context × Input,
```

retains the opaque context word, invokes the client on the raw second
component, and emits

```text
Context × Output.
```

Only machine syntax and configuration vocabulary live here.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2ProductMapSecond

open Turing

noncomputable section

variable {Context Input Output : Type}
variable {contextEncoding : BitEncoding Context}
variable {inputEncoding : BitEncoding Input}
variable {outputEncoding : BitEncoding Output}
variable {function : Input → Output}

/-- Standard client witness accepted by the retained-context host. -/
abbrev ClientWitness
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (function : Input → Output) :=
  Turing.TM2ComputableInPolyTime
    inputEncoding.encode outputEncoding.encode function

/-- Independently audited client machine embedded by the host. -/
abbrev inner
    (witness :
      ClientWitness inputEncoding outputEncoding function) :
    Turing.FinTM2 :=
  witness.tm

/-- Caller-owned Boolean stacks. -/
inductive OuterStack
  | input
  | contextReverse
  | argumentReverse
  | resultReverse
  | output
  deriving DecidableEq

instance : Fintype OuterStack where
  elems :=
    {.input, .contextReverse, .argumentReverse,
      .resultReverse, .output}
  complete stack := by
    cases stack <;> simp

/-- Caller phases around the single client invocation. -/
inductive OuterLabel
  | contextToken
  | contextPayload
  | reverseArgument
  | restoreArgument
  | collect
  | emitResult
  | pushDelimiter
  | emitContext
  deriving DecidableEq

instance : Fintype OuterLabel where
  elems :=
    {.contextToken, .contextPayload,
      .reverseArgument, .restoreArgument,
      .collect, .emitResult,
      .pushDelimiter, .emitContext}
  complete label := by
    cases label <;> simp

/-- Every caller-owned stack stores Boolean symbols. -/
abbrev outerAlphabet (_ : OuterStack) : Type :=
  Bool

/-- Caller finite control buffers one popped external Boolean. -/
abbrev OuterState :=
  Option Bool

abbrev Stack
    (witness :
      ClientWitness inputEncoding outputEncoding function) :=
  TM2Subroutine.Stack (inner witness) OuterStack

abbrev StackAlphabet
    (witness :
      ClientWitness inputEncoding outputEncoding function) :=
  TM2Subroutine.StackAlphabet
    (inner witness) outerAlphabet

abbrev Label
    (witness :
      ClientWitness inputEncoding outputEncoding function) :=
  TM2Subroutine.Label (inner witness) OuterLabel

abbrev State
    (witness :
      ClientWitness inputEncoding outputEncoding function) :=
  TM2Subroutine.State (inner witness) OuterState

/-- Store one caller Boolean without disturbing the inner finite control. -/
def storeOuter
    (witness :
      ClientWitness inputEncoding outputEncoding function)
    (state : State witness)
    (value : Option Bool) :
    State witness :=
  (value, state.2)

/-- Translate one client-output symbol back to an external Boolean. -/
def storeInnerOutput
    (witness :
      ClientWitness inputEncoding outputEncoding function)
    (state : State witness)
    (value :
      Option
        ((inner witness).Γ
          (inner witness).k₁)) :
    State witness :=
  (value.map witness.outputAlphabet, state.2)

/-- Reset both finite controls at the public halt. -/
def resetState
    (witness :
      ClientWitness inputEncoding outputEncoding function)
    (_ : State witness) :
    State witness :=
  (none, (inner witness).initialState)

/-- Caller program surrounding one returning client call. -/
def outerProgram
    (witness :
      ClientWitness inputEncoding outputEncoding function) :
    OuterLabel →
      Turing.TM2.Stmt
        (StackAlphabet witness)
        (Label witness)
        (State witness)
  | .contextToken =>
      .pop (.inl .input) (storeOuter witness)
        (.branch (fun state => state.1.isSome)
          (.branch (fun state => state.1.getD false)
            (.goto fun _ => .inl .reverseArgument)
            (.goto fun _ => .inl .contextPayload))
          .halt)
  | .contextPayload =>
      .pop (.inl .input) (storeOuter witness)
        (.branch (fun state => state.1.isSome)
          (.push (.inl .contextReverse)
            (fun state => state.1.getD false)
            (.goto fun _ => .inl .contextToken))
          .halt)
  | .reverseArgument =>
      .pop (.inl .input) (storeOuter witness)
        (.branch (fun state => state.1.isSome)
          (.push (.inl .argumentReverse)
            (fun state => state.1.getD false)
            (.goto fun _ => .inl .reverseArgument))
          (.goto fun _ => .inl .restoreArgument))
  | .restoreArgument =>
      .pop (.inl .argumentReverse) (storeOuter witness)
        (.branch (fun state => state.1.isSome)
          (.push (.inr (inner witness).k₀)
            (fun state =>
              witness.inputAlphabet.invFun
                (state.1.getD false))
            (.goto fun _ => .inl .restoreArgument))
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
          (.push (.inl .resultReverse)
            (fun state => state.1.getD false)
            (.goto fun _ => .inl .collect))
          (.goto fun _ => .inl .emitResult))
  | .emitResult =>
      .pop (.inl .resultReverse)
        (storeOuter witness)
        (.branch (fun state => state.1.isSome)
          (.push (.inl .output)
            (fun state => state.1.getD false)
            (.goto fun _ => .inl .emitResult))
          (.goto fun _ => .inl .pushDelimiter))
  | .pushDelimiter =>
      .push (.inl .output) (fun _ => true)
        (.goto fun _ => .inl .emitContext)
  | .emitContext =>
      .pop (.inl .contextReverse)
        (storeOuter witness)
        (.branch (fun state => state.1.isSome)
          (.push (.inl .output)
            (fun state => state.1.getD false)
            (.push (.inl .output) (fun _ => false)
              (.goto fun _ => .inl .emitContext)))
          (.load (resetState witness) .halt))

/-- Complete finite host with the supplied client embedded as a returning
subroutine. -/
abbrev machine
    (witness :
      ClientWitness inputEncoding outputEncoding function) :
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
      main := .inl .contextToken
      σ := State witness
      initialState :=
        (none, (inner witness).initialState)
      m :=
        TM2Subroutine.program
          (inner witness) outerAlphabet .collect
          (outerProgram witness) }

/-- Caller-owned stack family. -/
def callerStacks
    (input contextReverse argumentReverse
      resultReverse output : List Bool) :
    OuterStack → List Bool
  | .input => input
  | .contextReverse => contextReverse
  | .argumentReverse => argumentReverse
  | .resultReverse => resultReverse
  | .output => output

/-- Empty complete client stack family. -/
def emptyInnerStacks
    (witness :
      ClientWitness inputEncoding outputEncoding function) :
    ∀ stack : (inner witness).K,
      List ((inner witness).Γ stack) :=
  fun _ => []

/-- Client input symbols corresponding to an external Boolean word. -/
def inputSymbols
    (witness :
      ClientWitness inputEncoding outputEncoding function)
    (bits : List Bool) :
    List
      ((inner witness).Γ
        (inner witness).k₀) :=
  bits.map witness.inputAlphabet.invFun

/-- Client output symbols corresponding to an external Boolean word. -/
def outputSymbols
    (witness :
      ClientWitness inputEncoding outputEncoding function)
    (bits : List Bool) :
    List
      ((inner witness).Γ
        (inner witness).k₁) :=
  bits.map witness.outputAlphabet.invFun

/-- Complete client stack family at its standard initial configuration. -/
def initInnerStacks
    (witness :
      ClientWitness inputEncoding outputEncoding function)
    (bits : List Bool) :
    ∀ stack : (inner witness).K,
      List ((inner witness).Γ stack) :=
  (Turing.initList
    (inner witness)
    (inputSymbols witness bits)).stk

/-- Complete client stack family at its standard halted-output
configuration. -/
def haltInnerStacks
    (witness :
      ClientWitness inputEncoding outputEncoding function)
    (bits : List Bool) :
    ∀ stack : (inner witness).K,
      List ((inner witness).Γ stack) :=
  (Turing.haltList
    (inner witness)
    (outputSymbols witness bits)).stk

/-- Complete stack family with caller and client stacks explicit. -/
@[simp]
def productStacks
    (witness :
      ClientWitness inputEncoding outputEncoding function)
    (input contextReverse argumentReverse
      resultReverse output : List Bool)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    ∀ stack : Stack witness,
      List ((StackAlphabet witness) stack)
  | .inl .input => input
  | .inl .contextReverse => contextReverse
  | .inl .argumentReverse => argumentReverse
  | .inl .resultReverse => resultReverse
  | .inl .output => output
  | .inr stack => innerStacks stack

/-- Named complete configuration used throughout the host audit. -/
def cfg
    (witness :
      ClientWitness inputEncoding outputEncoding function)
    (label : Label witness)
    (buffer : OuterState)
    (input contextReverse argumentReverse
      resultReverse output : List Bool)
    (innerState : (inner witness).σ)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    (machine witness).Cfg where
  l := some label
  var := (buffer, innerState)
  stk :=
    productStacks witness input contextReverse
      argumentReverse resultReverse output innerStacks

end

end Undec.Core.Holant.Complexity.TM2ProductMapSecond
