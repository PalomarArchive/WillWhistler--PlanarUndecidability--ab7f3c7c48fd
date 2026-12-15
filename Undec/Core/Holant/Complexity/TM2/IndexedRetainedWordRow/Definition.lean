module

public import Undec.Core.Holant.Complexity.TM2.IndexedRetainedWordRow.Semantics
public import Undec.Core.Holant.Complexity.TM2.Subroutine

/-!
# Finite indexed retained-value row host

This module defines the finite host which invokes an independently audited
standard TM2 client once for every physical frame of a retained-value row.
The client contract is

```lean
Retained × (ℕ × Entry) → Result.
```

The caller owns a canonical little-endian `index` stack.  Before a client
call it reverses that word into `indexReverse`, restores it while building
the client's self-delimiting index frame, and leaves both private reversal
storage and the client stacks clean.  After the result frame has been
emitted, a separate carry phase increments the canonical counter exactly
once.  Thus the represented index never controls an outer loop.

Only machine syntax and explicit configuration vocabulary live here.
Local equations, exact phase runs, bounds, and endpoints are split into
subsequent audit modules.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2IndexedRetainedWordRow

open Turing

noncomputable section

variable {Retained Entry Result : Type}
variable {retainedEncoding : BitEncoding Retained}
variable {entryEncoding : BitEncoding Entry}
variable {resultEncoding : BitEncoding Result}
variable {transform :
  Retained × (ℕ × Entry) → Result}

/-- Standard witness type accepted by the indexed host. -/
abbrev EntryWitness
    (retainedEncoding : BitEncoding Retained)
    (entryEncoding : BitEncoding Entry)
    (resultEncoding : BitEncoding Result)
    (transform : Retained × (ℕ × Entry) → Result) :=
  Turing.TM2ComputableInPolyTime
    (entryInputEncoding retainedEncoding
      entryEncoding).encode
    resultEncoding.encode
    transform

/-- Independently audited client embedded by the host. -/
abbrev inner
    (witness :
      EntryWitness retainedEncoding entryEncoding
        resultEncoding transform) :
    Turing.FinTM2 :=
  witness.tm

/-- Caller-owned Boolean stacks.  `index` is canonical at every row-scan
boundary; `indexReverse` and `carry` are private to disjoint phases. -/
inductive OuterStack
  | input
  | retainedReverse
  | retainedScratch
  | entryReverse
  | index
  | indexReverse
  | carry
  | resultReverse
  | output
  deriving DecidableEq

instance : Fintype OuterStack where
  elems :=
    {.input, .retainedReverse, .retainedScratch,
      .entryReverse, .index, .indexReverse, .carry,
      .resultReverse, .output}
  complete stack := by
    cases stack <;> simp

/-- Caller phases around one indexed client invocation. -/
inductive OuterLabel
  | initialise
  | firstToken
  | firstPayload
  | listToken
  | listPayload
  | listControl
  | moveEntry
  | reverseIndex
  | pushIndexDelimiter
  | buildIndex
  | buildRetained
  | restoreRetained
  | collect
  | beginFrame
  | emitFrame
  | increment
  | restoreCarry
  | dropRetained
  | dropIndex
  deriving DecidableEq

instance : Fintype OuterLabel where
  elems :=
    {.initialise, .firstToken, .firstPayload,
      .listToken, .listPayload, .listControl,
      .moveEntry, .reverseIndex,
      .pushIndexDelimiter, .buildIndex,
      .buildRetained, .restoreRetained, .collect,
      .beginFrame, .emitFrame, .increment,
      .restoreCarry, .dropRetained, .dropIndex}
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

/-- Store one caller Boolean without disturbing the client control. -/
def storeOuter
    (witness :
      EntryWitness retainedEncoding entryEncoding
        resultEncoding transform)
    (state : State witness)
    (value : Option Bool) :
    State witness :=
  (value, state.2)

/-- Translate one client-output symbol back to its external Boolean. -/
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

/-- Clear only the caller buffer between physical frames. -/
def clearOuter
    (witness :
      EntryWitness retainedEncoding entryEncoding
        resultEncoding transform)
    (state : State witness) :
    State witness :=
  (none, state.2)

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
          (.goto fun _ => .inl .reverseIndex))
  | .reverseIndex =>
      .pop (.inl .index) (storeOuter witness)
        (.branch (fun state => state.1.isSome)
          (.push (.inl .indexReverse)
            (fun state => state.1.getD false)
            (.goto fun _ => .inl .reverseIndex))
          (.goto fun _ => .inl .pushIndexDelimiter))
  | .pushIndexDelimiter =>
      .push (.inr (inner witness).k₀)
        (fun _ =>
          witness.inputAlphabet.invFun true)
        (.goto fun _ => .inl .buildIndex)
  | .buildIndex =>
      .pop (.inl .indexReverse) (storeOuter witness)
        (.branch (fun state => state.1.isSome)
          (.push (.inl .index)
            (fun state => state.1.getD false)
            (.push (.inr (inner witness).k₀)
              (fun state =>
                witness.inputAlphabet.invFun
                  (state.1.getD false))
              (.push (.inr (inner witness).k₀)
                (fun _ =>
                  witness.inputAlphabet.invFun false)
                (.goto fun _ => .inl .buildIndex))))
          (.push (.inr (inner witness).k₀)
            (fun _ =>
              witness.inputAlphabet.invFun true)
            (.goto fun _ => .inl .buildRetained)))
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
          (.goto fun _ => .inl .increment))
  | .increment =>
      .pop (.inl .index) (storeOuter witness)
        (.branch (fun state => state.1.isSome)
          (.branch (fun state => state.1.getD false)
            (.push (.inl .carry) (fun _ => true)
              (.goto fun _ => .inl .increment))
            (.push (.inl .index) (fun _ => true)
              (.goto fun _ => .inl .restoreCarry)))
          (.push (.inl .index) (fun _ => true)
            (.goto fun _ => .inl .restoreCarry)))
  | .restoreCarry =>
      .pop (.inl .carry) (storeOuter witness)
        (.branch (fun state => state.1.isSome)
          (.push (.inl .index) (fun _ => false)
            (.goto fun _ => .inl .restoreCarry))
          (.load (clearOuter witness)
            (.goto fun _ => .inl .listToken)))
  | .dropRetained =>
      .pop (.inl .retainedReverse)
        (storeOuter witness)
        (.branch (fun state => state.1.isSome)
          (.goto fun _ => .inl .dropRetained)
          (.goto fun _ => .inl .dropIndex))
  | .dropIndex =>
      .pop (.inl .index) (storeOuter witness)
        (.branch (fun state => state.1.isSome)
          (.goto fun _ => .inl .dropIndex)
          (.load (resetState witness) .halt))

/-- Complete indexed row host with the client embedded as a returning
subroutine. -/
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
      entryReverse index indexReverse carry
      resultReverse output : List Bool) :
    OuterStack → List Bool
  | .input => input
  | .retainedReverse => retainedReverse
  | .retainedScratch => retainedScratch
  | .entryReverse => entryReverse
  | .index => index
  | .indexReverse => indexReverse
  | .carry => carry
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

/-- Complete stack family with all caller and client stacks explicit. -/
@[simp]
def rowStacks
    (witness :
      EntryWitness retainedEncoding entryEncoding
        resultEncoding transform)
    (input retainedReverse retainedScratch
      entryReverse index indexReverse carry
      resultReverse output : List Bool)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    ∀ stack : Stack witness,
      List ((StackAlphabet witness) stack)
  | .inl .input => input
  | .inl .retainedReverse => retainedReverse
  | .inl .retainedScratch => retainedScratch
  | .inl .entryReverse => entryReverse
  | .inl .index => index
  | .inl .indexReverse => indexReverse
  | .inl .carry => carry
  | .inl .resultReverse => resultReverse
  | .inl .output => output
  | .inr stack => innerStacks stack

/-- The caller-visible invariant is exactly the returning-subroutine stack
layout. -/
theorem rowStacks_eq_liftStacks
    (witness :
      EntryWitness retainedEncoding entryEncoding
        resultEncoding transform)
    (input retainedReverse retainedScratch
      entryReverse index indexReverse carry
      resultReverse output : List Bool)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    rowStacks witness input retainedReverse
        retainedScratch entryReverse index indexReverse
        carry resultReverse output innerStacks =
      TM2Subroutine.liftStacks
        (inner witness) outerAlphabet
        (callerStacks input retainedReverse
          retainedScratch entryReverse index
          indexReverse carry resultReverse output)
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
      entryReverse index indexReverse carry
      resultReverse output : List Bool)
    (innerState : (inner witness).σ)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    (machine witness).Cfg where
  l := some label
  var := (outerState, innerState)
  stk :=
    rowStacks witness input retainedReverse
      retainedScratch entryReverse index indexReverse
      carry resultReverse output innerStacks

end

end Undec.Core.Holant.Complexity.TM2IndexedRetainedWordRow
