module

public import Undec.Core.Holant.Complexity.TM2.RetainedWordRow.Semantics
public import Undec.Core.Holant.Complexity.TM2.Subroutine

/-!
# Generic retained-value row host

This module defines the finite host used to map an independently audited
retained-value/word program over a canonically framed row.  The client
supplies a
standard Boolean-input, Boolean-output polynomial-time TM2 witness for

```lean
Retained × Entry → Result.
```

The host:

1. parses and retains the encoded first component once;
2. unframes one row entry at a time;
3. reconstructs the client's exact product input;
4. invokes the client's machine through `TM2Subroutine`;
5. reframes the returned Boolean word; and
6. emits transformed frames in reverse order.

A separate generic framed-list reversal restores source order.  The
definition refers to the client's input and output stacks only through the
alphabet equivalences contained in the standard witness.  It therefore
does not assume a particular inner stack, label, or state layout.

Only machine syntax and configuration vocabulary live here.  Local
transition equations, exact/bounded runs, complexity bounds, and public
endpoints are split into subsequent audit modules.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2RetainedWordRow

open Turing

noncomputable section

variable {Retained Entry Result : Type}
variable {retainedEncoding : BitEncoding Retained}
variable {entryEncoding : BitEncoding Entry}
variable {resultEncoding : BitEncoding Result}
variable {transform :
  Retained × Entry → Result}

/-- Standard witness type accepted by the generic host. -/
abbrev EntryWitness
    (retainedEncoding : BitEncoding Retained)
    (entryEncoding : BitEncoding Entry)
    (resultEncoding : BitEncoding Result)
    (transform :
      Retained × Entry → Result) :=
  Turing.TM2ComputableInPolyTime
    (entryInputEncoding retainedEncoding
      entryEncoding).encode
    resultEncoding.encode
    transform

/-- Independently audited client machine embedded by the host. -/
abbrev inner
    (witness :
      EntryWitness retainedEncoding entryEncoding
        resultEncoding transform) :
    Turing.FinTM2 :=
  witness.tm

/-- Caller-owned Boolean stacks. -/
inductive OuterStack
  | input
  | retainedReverse
  | retainedScratch
  | entryReverse
  | resultReverse
  | output
  deriving DecidableEq

instance : Fintype OuterStack where
  elems :=
    {.input, .retainedReverse, .retainedScratch,
      .entryReverse, .resultReverse, .output}
  complete stack := by
    cases stack <;> simp

/-- Caller phases around one entry-program invocation. -/
inductive OuterLabel
  | initialise
  | firstToken
  | firstPayload
  | listToken
  | listPayload
  | listControl
  | moveEntry
  | pushDelimiter
  | buildRetained
  | restoreRetained
  | collect
  | beginFrame
  | emitFrame
  | dropRetained
  deriving DecidableEq

instance : Fintype OuterLabel where
  elems :=
    {.initialise, .firstToken, .firstPayload,
      .listToken, .listPayload, .listControl,
      .moveEntry, .pushDelimiter, .buildRetained,
      .restoreRetained, .collect, .beginFrame,
      .emitFrame, .dropRetained}
  complete label := by
    cases label <;> simp

/-- Every caller-owned stack stores Boolean symbols. -/
abbrev outerAlphabet (_ : OuterStack) : Type :=
  Bool

/-- Caller finite control buffers one popped external Boolean. -/
abbrev OuterState :=
  Option Bool

/-- Complete caller/subroutine layouts. -/
abbrev Stack
    (witness :
      EntryWitness retainedEncoding entryEncoding
        resultEncoding transform) :=
  TM2Subroutine.Stack (inner witness) OuterStack

abbrev StackAlphabet
    (witness :
      EntryWitness retainedEncoding entryEncoding
        resultEncoding transform) :=
  TM2Subroutine.StackAlphabet
    (inner witness) outerAlphabet

abbrev Label
    (witness :
      EntryWitness retainedEncoding entryEncoding
        resultEncoding transform) :=
  TM2Subroutine.Label (inner witness) OuterLabel

abbrev State
    (witness :
      EntryWitness retainedEncoding entryEncoding
        resultEncoding transform) :=
  TM2Subroutine.State (inner witness) OuterState

/-- Store one caller Boolean without disturbing the inner finite control. -/
def storeOuter
    (witness :
      EntryWitness retainedEncoding entryEncoding
        resultEncoding transform)
    (state : State witness)
    (value : Option Bool) :
    State witness :=
  (value, state.2)

/-- Translate one client-output symbol back to its external Boolean and
store it in caller control. -/
def storeInnerOutput
    (witness :
      EntryWitness retainedEncoding entryEncoding
        resultEncoding transform)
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
      EntryWitness retainedEncoding entryEncoding
        resultEncoding transform)
    (_ : State witness) :
    State witness :=
  (none, (inner witness).initialState)

/-- Caller program around the generic returning subroutine. -/
def outerProgram
    (witness :
      EntryWitness retainedEncoding entryEncoding
        resultEncoding transform) :
    OuterLabel →
      Turing.TM2.Stmt
        (StackAlphabet witness)
        (Label witness)
        (State witness)
  | .initialise =>
      .push (.inl .output) (fun _ => true)
        (.push (.inl .output) (fun _ => true)
          (.goto fun _ => .inl .firstToken))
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
          (.push (.inl .retainedReverse)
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
            (.goto fun _ => .inl .dropRetained)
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
        (.goto fun _ => .inl .buildRetained)
  | .buildRetained =>
      .pop (.inl .retainedReverse)
        (storeOuter witness)
        (.branch (fun state => state.1.isSome)
          (.push (.inl .retainedScratch)
            (fun state => state.1.getD false)
            (.push (.inr (inner witness).k₀)
              (fun state =>
                witness.inputAlphabet.invFun
                  (state.1.getD false))
              (.push (.inr (inner witness).k₀)
                (fun _ =>
                  witness.inputAlphabet.invFun false)
                (.goto fun _ =>
                  .inl .buildRetained))))
          (.goto fun _ => .inl .restoreRetained))
  | .restoreRetained =>
      .pop (.inl .retainedScratch)
        (storeOuter witness)
        (.branch (fun state => state.1.isSome)
          (.push (.inl .retainedReverse)
            (fun state => state.1.getD false)
            (.goto fun _ =>
              .inl .restoreRetained))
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
          (.goto fun _ => .inl .beginFrame))
  | .beginFrame =>
      .push (.inl .output) (fun _ => false)
        (.push (.inl .output) (fun _ => true)
          (.goto fun _ => .inl .emitFrame))
  | .emitFrame =>
      .pop (.inl .resultReverse)
        (storeOuter witness)
        (.branch (fun state => state.1.isSome)
          (.push (.inl .output)
            (fun state => state.1.getD false)
            (.push (.inl .output) (fun _ => false)
              (.goto fun _ => .inl .emitFrame)))
          (.goto fun _ => .inl .listToken))
  | .dropRetained =>
      .pop (.inl .retainedReverse)
        (storeOuter witness)
        (.branch (fun state => state.1.isSome)
          (.goto fun _ => .inl .dropRetained)
          (.load (resetState witness) .halt))

/-- Complete generic row host with the supplied entry program embedded as a
returning subroutine. -/
abbrev machine
    (witness :
      EntryWitness retainedEncoding entryEncoding
        resultEncoding transform) :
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
      main := .inl .initialise
      σ := State witness
      initialState :=
        (none, (inner witness).initialState)
      m :=
        TM2Subroutine.program
          (inner witness) outerAlphabet .collect
          (outerProgram witness) }

/-- Caller-owned stack family. -/
def callerStacks
    (input retainedReverse retainedScratch
      entryReverse resultReverse output :
      List Bool) :
    OuterStack → List Bool
  | .input => input
  | .retainedReverse => retainedReverse
  | .retainedScratch => retainedScratch
  | .entryReverse => entryReverse
  | .resultReverse => resultReverse
  | .output => output

/-- Empty complete client-machine stack family. -/
def emptyInnerStacks
    (witness :
      EntryWitness retainedEncoding entryEncoding
        resultEncoding transform) :
    ∀ stack : (inner witness).K,
      List ((inner witness).Γ stack) :=
  fun _ => []

/-- Client input symbols corresponding to an external Boolean word. -/
def inputSymbols
    (witness :
      EntryWitness retainedEncoding entryEncoding
        resultEncoding transform)
    (bits : List Bool) :
    List
      ((inner witness).Γ
        (inner witness).k₀) :=
  bits.map witness.inputAlphabet.invFun

/-- Client output symbols corresponding to an external Boolean word. -/
def outputSymbols
    (witness :
      EntryWitness retainedEncoding entryEncoding
        resultEncoding transform)
    (bits : List Bool) :
    List
      ((inner witness).Γ
        (inner witness).k₁) :=
  bits.map witness.outputAlphabet.invFun

/-- Complete client stack family at its standard initial configuration. -/
def initInnerStacks
    (witness :
      EntryWitness retainedEncoding entryEncoding
        resultEncoding transform)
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
      EntryWitness retainedEncoding entryEncoding
        resultEncoding transform)
    (bits : List Bool) :
    ∀ stack : (inner witness).K,
      List ((inner witness).Γ stack) :=
  (Turing.haltList
    (inner witness)
    (outputSymbols witness bits)).stk

/-- Complete stack family with caller and client stacks explicit. -/
@[simp]
def rowStacks
    (witness :
      EntryWitness retainedEncoding entryEncoding
        resultEncoding transform)
    (input retainedReverse retainedScratch
      entryReverse resultReverse output :
      List Bool)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    ∀ stack : Stack witness,
      List ((StackAlphabet witness) stack)
  | .inl .input => input
  | .inl .retainedReverse => retainedReverse
  | .inl .retainedScratch => retainedScratch
  | .inl .entryReverse => entryReverse
  | .inl .resultReverse => resultReverse
  | .inl .output => output
  | .inr stack => innerStacks stack

/-- The caller-visible invariant is exactly the generic returning-subroutine
stack layout. -/
theorem rowStacks_eq_liftStacks
    (witness :
      EntryWitness retainedEncoding entryEncoding
        resultEncoding transform)
    (input retainedReverse retainedScratch
      entryReverse resultReverse output :
      List Bool)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    rowStacks witness input retainedReverse
        retainedScratch entryReverse resultReverse
        output innerStacks =
      TM2Subroutine.liftStacks
        (inner witness) outerAlphabet
        (callerStacks input retainedReverse
          retainedScratch entryReverse
          resultReverse output)
        innerStacks := by
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;> rfl
  | inr stack =>
      rfl

/-- Caller-visible configuration vocabulary. -/
def cfg
    (witness :
      EntryWitness retainedEncoding entryEncoding
        resultEncoding transform)
    (label : Label witness)
    (outerState : OuterState)
    (input retainedReverse retainedScratch
      entryReverse resultReverse output :
      List Bool)
    (innerState : (inner witness).σ)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    (machine witness).Cfg where
  l := some label
  var := (outerState, innerState)
  stk :=
    rowStacks witness input retainedReverse
      retainedScratch entryReverse resultReverse
      output innerStacks

end

end Undec.Core.Holant.Complexity.TM2RetainedWordRow
