module

public import Undec.Core.Holant.Complexity.TM2.Alternative
public import Undec.Core.Holant.Complexity.TM2.BinaryBoundaryRecord.Definition

/-!
# Fixed-field raw-word boundary-record machine

This module defines the finite host which routes the fixed boundary-record
encoding.  It embeds two independently audited programs as callable branches:

* the shared-bound attachment-row map; and
* framed semantic-list reversal.

The host copies the unchanged outer fields into one reverse accumulator,
retains the boundary word while copying its singleton row, unframes each
changed row into the selected branch, reframes the result, copies the
variable port-row tail, and finally restores complete output order.

Only machine syntax and configuration vocabulary live here.  Exact runs and
the polynomial bound are proved in subsequent modules.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryBoundaryRecord

open Turing

noncomputable section

/-- Concrete completed attachment-row program used by the first branch. -/
abbrev attachmentWitness :
    Turing.TM2ComputableInPolyTime
      TM2BinaryAttachmentRow.inputEncoding.encode
      TM2BinaryAttachmentRow.outputEncoding.encode
      TM2BinaryAttachmentRowMap.reflectAttachmentRowWords :=
  TM2BinaryAttachmentRowMap.reflectAttachmentRowWordsPolytimeWitness

/-- Concrete framed row-reversal program used by the second branch. -/
abbrev boundaryWitness :
    Turing.TM2ComputableInPolyTime
      (listBitEncoding bitstringEncoding).encode
      (listBitEncoding bitstringEncoding).encode
      List.reverse :=
  TM2FramedList.reversePolytimeWitness bitstringEncoding

/-- First and second callable machine packages. -/
abbrev firstAux :
    Turing.TM2ComputableAux Bool Bool :=
  attachmentWitness.toTM2ComputableAux

abbrev secondAux :
    Turing.TM2ComputableAux Bool Bool :=
  boundaryWitness.toTM2ComputableAux

/-- Disjoint alternative machine containing both completed row programs. -/
abbrev inner : Turing.FinTM2 :=
  TM2Alternative.machine firstAux secondAux

/-- Changed field whose subroutine is currently being prepared or
collected. -/
inductive Action
  | attachment
  | boundaryFlag
  deriving DecidableEq

instance : Fintype Action where
  elems := {.attachment, .boundaryFlag}
  complete action := by
    cases action <;> simp

/-- Unchanged fixed field currently being copied. -/
inductive CopyField
  | flagCount
  | vertexCount
  | circles
  | pairing
  | arity
  deriving DecidableEq

instance : Fintype CopyField where
  elems :=
    {.flagCount, .vertexCount, .circles, .pairing, .arity}
  complete field := by
    cases field <;> simp

/-- Position inside the singleton boundary-count row's inner framing. -/
inductive BoundaryStage
  | token
  | payload
  | control
  | done
  deriving DecidableEq

instance : Fintype BoundaryStage where
  elems := {.token, .payload, .control, .done}
  complete stage := by
    cases stage <;> simp

/-- Caller-owned Boolean stacks.  Every stack of either embedded program
lives in the disjoint inner summand. -/
inductive OuterStack
  | input
  | boundaryReverse
  | boundaryScratch
  | fieldReverse
  | outputReverse
  | output
  deriving DecidableEq

instance : Fintype OuterStack where
  elems :=
    {.input, .boundaryReverse, .boundaryScratch,
      .fieldReverse, .outputReverse, .output}
  complete stack := by
    cases stack <;> simp

/-- Caller phases around the two row-subroutine invocations. -/
inductive OuterLabel
  | copyField (field : CopyField)
  | boundaryField (stage : BoundaryStage)
  | transformField (action : Action)
  | moveField (action : Action)
  | pushBoundDelimiter
  | buildBound
  | restoreBound
  | collectDispatch
  | collect (action : Action)
  | copyTail
  | dropBoundary
  | emitOutput
  deriving DecidableEq, Fintype

/-- Finite caller control: one popped Boolean and the selected changed
field. -/
structure OuterState where
  buffer : Option Bool
  action : Action
  deriving DecidableEq, Fintype

/-- Initial caller control. -/
def initialOuterState : OuterState where
  buffer := none
  action := .attachment

/-- Every caller-owned stack stores Boolean symbols. -/
abbrev outerAlphabet (_ : OuterStack) : Type :=
  Bool

/-- Complete host/subroutine layouts. -/
abbrev Stack :=
  TM2Subroutine.Stack inner OuterStack

abbrev StackAlphabet :=
  TM2Subroutine.StackAlphabet inner outerAlphabet

abbrev Label :=
  TM2Subroutine.Label inner OuterLabel

abbrev State :=
  TM2Subroutine.State inner OuterState

/-- Store one caller Boolean without disturbing the selected action or
inner finite control. -/
def storeOuter
    (state : State) (value : Option Bool) : State :=
  ({ state.1 with buffer := value }, state.2)

/-- Select one changed field and clear the caller buffer. -/
def selectAction
    (state : State) (action : Action) : State :=
  ({ buffer := none, action := action }, state.2)

/-- Reset both finite controls at a public halt. -/
def resetState (_ : State) : State :=
  (initialOuterState, inner.initialState)

/-- Translate a first-program output symbol to its common Boolean external
alphabet and store it in caller control. -/
def storeFirstOutput
    (state : State)
    (value :
      Option
        (firstAux.tm.Γ firstAux.tm.k₁)) : State :=
  ({ state.1 with
      buffer := value.map firstAux.outputAlphabet },
    state.2)

/-- Translate a second-program output symbol to its common Boolean external
alphabet and store it in caller control. -/
def storeSecondOutput
    (state : State)
    (value :
      Option
        (secondAux.tm.Γ secondAux.tm.k₁)) : State :=
  ({ state.1 with
      buffer := value.map secondAux.outputAlphabet },
    state.2)

/-- First program's selected input stack in the alternative layout. -/
abbrev firstInputStack : inner.K :=
  .inl firstAux.tm.k₀

/-- First program's selected output stack in the alternative layout. -/
abbrev firstOutputStack : inner.K :=
  .inl firstAux.tm.k₁

/-- Second program's selected input stack in the alternative layout. -/
abbrev secondInputStack : inner.K :=
  .inr (.inl secondAux.tm.k₀)

/-- Second program's selected output stack in the alternative layout. -/
abbrev secondOutputStack : inner.K :=
  .inr (.inl secondAux.tm.k₁)

/-- Begin the phase following one unchanged fixed field. -/
def afterCopy : CopyField → OuterLabel
  | .flagCount => .copyField .vertexCount
  | .vertexCount => .boundaryField .token
  | .circles => .transformField .attachment
  | .pairing => .copyField .arity
  | .arity => .transformField .boundaryFlag

/-- Begin the phase following one transformed field. -/
def afterCollect : Action → OuterLabel
  | .attachment => .copyField .pairing
  | .boundaryFlag => .copyTail

/-- Transition after copying one raw inner bit of the singleton boundary
row. -/
def afterBoundaryBit
    (stage : BoundaryStage) :
    Turing.TM2.Stmt StackAlphabet Label State :=
  match stage with
  | .token =>
      .branch (fun state => state.1.buffer.getD false)
        (.goto fun _ =>
          .inl (.boundaryField .control))
        (.goto fun _ =>
          .inl (.boundaryField .payload))
  | .payload =>
      .push (.inl .boundaryReverse)
        (fun state => state.1.buffer.getD false)
        (.goto fun _ =>
          .inl (.boundaryField .token))
  | .control =>
      .branch (fun state => state.1.buffer.getD false)
        (.goto fun _ =>
          .inl (.boundaryField .done))
        (.goto fun _ =>
          .inl (.boundaryField .token))
  | .done =>
      .goto fun _ =>
        .inl (.boundaryField .done)

/-- Copy one complete outer field token, retaining physical order only in
the final reverse accumulator. -/
def copyFieldStatement
    (field : CopyField) :
    Turing.TM2.Stmt StackAlphabet Label State :=
  .pop (.inl .input) storeOuter
    (.branch (fun state => state.1.buffer.isSome)
      (.push (.inl .outputReverse)
        (fun state => state.1.buffer.getD false)
        (.branch (fun state => state.1.buffer.getD false)
          (.pop (.inl .input) storeOuter
            (.branch (fun state => state.1.buffer.isSome)
              (.push (.inl .outputReverse)
                (fun state => state.1.buffer.getD false)
                (.goto fun _ =>
                  .inl (afterCopy field)))
              .halt))
          (.pop (.inl .input) storeOuter
            (.branch (fun state => state.1.buffer.isSome)
              (.push (.inl .outputReverse)
                (fun state => state.1.buffer.getD false)
                (.goto fun _ =>
                  .inl (.copyField field)))
              .halt))))
      .halt)

/-- Copy and inspect one outer token of the singleton boundary-count row. -/
def boundaryFieldStatement
    (stage : BoundaryStage) :
    Turing.TM2.Stmt StackAlphabet Label State :=
  .pop (.inl .input) storeOuter
    (.branch (fun state => state.1.buffer.isSome)
      (.push (.inl .outputReverse)
        (fun state => state.1.buffer.getD false)
        (.branch (fun state => state.1.buffer.getD false)
          (.pop (.inl .input) storeOuter
            (.branch (fun state => state.1.buffer.isSome)
              (.push (.inl .outputReverse)
                (fun state => state.1.buffer.getD false)
                (.goto fun _ =>
                  .inl (.copyField .circles)))
              .halt))
          (.pop (.inl .input) storeOuter
            (.branch (fun state => state.1.buffer.isSome)
              (.push (.inl .outputReverse)
                (fun state => state.1.buffer.getD false)
                (afterBoundaryBit stage))
              .halt))))
      .halt)

/-- Unframe one outer changed-field token into a reverse scratch word. -/
def transformFieldStatement
    (action : Action) :
    Turing.TM2.Stmt StackAlphabet Label State :=
  .pop (.inl .input) storeOuter
    (.branch (fun state => state.1.buffer.isSome)
      (.branch (fun state => state.1.buffer.getD false)
        (.pop (.inl .input) storeOuter
          (.branch (fun state => state.1.buffer.isSome)
            (.load
              (fun state =>
                selectAction state action)
              (.goto fun _ =>
                .inl (.moveField action)))
            .halt))
        (.pop (.inl .input) storeOuter
          (.branch (fun state => state.1.buffer.isSome)
            (.push (.inl .fieldReverse)
              (fun state => state.1.buffer.getD false)
              (.goto fun _ =>
                .inl (.transformField action)))
            .halt)))
      .halt)

/-- Move one unframed row bit into the selected branch input stack. -/
def moveFieldStatement
    (action : Action) :
    Turing.TM2.Stmt StackAlphabet Label State :=
  match action with
  | .attachment =>
      .pop (.inl .fieldReverse) storeOuter
        (.branch (fun state => state.1.buffer.isSome)
          (.push (.inr firstInputStack)
            (fun state =>
              firstAux.inputAlphabet.invFun
                (state.1.buffer.getD false))
            (.goto fun _ =>
              .inl (.moveField .attachment)))
          (.goto fun _ =>
            .inl .pushBoundDelimiter))
  | .boundaryFlag =>
      .pop (.inl .fieldReverse) storeOuter
        (.branch (fun state => state.1.buffer.isSome)
          (.push (.inr secondInputStack)
            (fun state =>
              secondAux.inputAlphabet.invFun
                (state.1.buffer.getD false))
            (.goto fun _ =>
              .inl (.moveField .boundaryFlag)))
          (.load
            (fun state =>
              (state.1, inner.initialState))
            (.goto fun _ =>
              .inr
                (.inr
                  (.inl secondAux.tm.main)))))

/-- Collect one branch's result and frame it as one outer row payload. -/
def collectStatement
    (action : Action) :
    Turing.TM2.Stmt StackAlphabet Label State :=
  match action with
  | .attachment =>
      .pop (.inr firstOutputStack) storeFirstOutput
        (.branch (fun state => state.1.buffer.isSome)
          (.push (.inl .outputReverse) (fun _ => false)
            (.push (.inl .outputReverse)
              (fun state => state.1.buffer.getD false)
              (.goto fun _ =>
                .inl (.collect .attachment))))
          (.push (.inl .outputReverse) (fun _ => true)
              (.push (.inl .outputReverse) (fun _ => false)
              (.load
                (fun _state =>
                  (initialOuterState,
                    inner.initialState))
                (.goto fun _ =>
                  .inl
                    (afterCollect .attachment))))))
  | .boundaryFlag =>
      .pop (.inr secondOutputStack) storeSecondOutput
        (.branch (fun state => state.1.buffer.isSome)
          (.push (.inl .outputReverse) (fun _ => false)
            (.push (.inl .outputReverse)
              (fun state => state.1.buffer.getD false)
              (.goto fun _ =>
                .inl (.collect .boundaryFlag))))
          (.push (.inl .outputReverse) (fun _ => true)
            (.push (.inl .outputReverse) (fun _ => false)
              (.load
                (fun _state =>
                  (initialOuterState,
                    inner.initialState))
                (.goto fun _ =>
                  .inl
                    (afterCollect .boundaryFlag))))))

/-- Complete caller program.  `collectDispatch` is the return address for
both embedded branches. -/
def outerProgram :
    OuterLabel →
      Turing.TM2.Stmt StackAlphabet Label State
  | .copyField field =>
      copyFieldStatement field
  | .boundaryField stage =>
      boundaryFieldStatement stage
  | .transformField action =>
      transformFieldStatement action
  | .moveField action =>
      moveFieldStatement action
  | .pushBoundDelimiter =>
      .push (.inr firstInputStack)
        (fun _ =>
          firstAux.inputAlphabet.invFun true)
        (.goto fun _ => .inl .buildBound)
  | .buildBound =>
      .pop (.inl .boundaryReverse) storeOuter
        (.branch (fun state => state.1.buffer.isSome)
          (.push (.inl .boundaryScratch)
            (fun state => state.1.buffer.getD false)
            (.push (.inr firstInputStack)
              (fun state =>
                firstAux.inputAlphabet.invFun
                  (state.1.buffer.getD false))
              (.push (.inr firstInputStack)
                (fun _ =>
                  firstAux.inputAlphabet.invFun false)
                (.goto fun _ => .inl .buildBound))))
          (.goto fun _ => .inl .restoreBound))
  | .restoreBound =>
      .pop (.inl .boundaryScratch) storeOuter
        (.branch (fun state => state.1.buffer.isSome)
          (.push (.inl .boundaryReverse)
            (fun state => state.1.buffer.getD false)
            (.goto fun _ => .inl .restoreBound))
          (.load
            (fun _state =>
              ({ buffer := none,
                  action := .attachment },
                inner.initialState))
            (.goto fun _ =>
              .inr (.inl firstAux.tm.main))))
  | .collectDispatch =>
      .branch
        (fun state =>
          decide (state.1.action = .attachment))
        (.goto fun _ =>
          .inl (.collect .attachment))
        (.goto fun _ =>
          .inl (.collect .boundaryFlag))
  | .collect action =>
      collectStatement action
  | .copyTail =>
      .pop (.inl .input) storeOuter
        (.branch (fun state => state.1.buffer.isSome)
          (.push (.inl .outputReverse)
            (fun state => state.1.buffer.getD false)
            (.goto fun _ => .inl .copyTail))
          (.goto fun _ => .inl .dropBoundary))
  | .dropBoundary =>
      .pop (.inl .boundaryReverse) storeOuter
        (.branch (fun state => state.1.buffer.isSome)
          (.goto fun _ => .inl .dropBoundary)
          (.goto fun _ => .inl .emitOutput))
  | .emitOutput =>
      .pop (.inl .outputReverse) storeOuter
        (.branch (fun state => state.1.buffer.isSome)
          (.push (.inl .output)
            (fun state => state.1.buffer.getD false)
            (.goto fun _ => .inl .emitOutput))
          (.load resetState .halt))

/-- Complete fixed-record router with both row programs embedded as one
returning alternative subroutine.  The transparent abbreviation lets local
transition audits expose the finite statement selected at each caller
label. -/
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
      main := .inl (.copyField .flagCount)
      σ := State
      initialState :=
        (initialOuterState,
          inner.initialState)
      m :=
        TM2Subroutine.program inner
          outerAlphabet .collectDispatch
          outerProgram }

/-- Caller-owned stack family. -/
def callerStacks
    (input boundaryReverse boundaryScratch
      fieldReverse outputReverse output :
      List Bool) :
    OuterStack → List Bool
  | .input => input
  | .boundaryReverse => boundaryReverse
  | .boundaryScratch => boundaryScratch
  | .fieldReverse => fieldReverse
  | .outputReverse => outputReverse
  | .output => output

/-- Empty complete alternative-machine stack family. -/
def emptyInnerStacks :
    ∀ stack : inner.K,
      List (inner.Γ stack) :=
  fun _ => []

/-- Complete stack family with caller and alternative stacks explicit. -/
@[simp]
def recordStacks
    (input boundaryReverse boundaryScratch
      fieldReverse outputReverse output :
      List Bool)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    ∀ stack : Stack,
      List (StackAlphabet stack)
  | .inl .input => input
  | .inl .boundaryReverse => boundaryReverse
  | .inl .boundaryScratch => boundaryScratch
  | .inl .fieldReverse => fieldReverse
  | .inl .outputReverse => outputReverse
  | .inl .output => output
  | .inr stack => innerStacks stack

/-- The explicit caller-visible invariant is exactly the generic returning
subroutine stack layout. -/
theorem recordStacks_eq_liftStacks
    (input boundaryReverse boundaryScratch
      fieldReverse outputReverse output :
      List Bool)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    recordStacks input boundaryReverse
        boundaryScratch fieldReverse
        outputReverse output innerStacks =
      TM2Subroutine.liftStacks inner outerAlphabet
        (callerStacks input boundaryReverse
          boundaryScratch fieldReverse
          outputReverse output)
        innerStacks := by
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;> rfl
  | inr stack =>
      rfl

/-- Caller-visible configuration vocabulary. -/
def cfg
    (label : Label)
    (outerState : OuterState)
    (input boundaryReverse boundaryScratch
      fieldReverse outputReverse output :
      List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.Cfg where
  l := some label
  var := (outerState, innerState)
  stk :=
    recordStacks input boundaryReverse
      boundaryScratch fieldReverse
      outputReverse output innerStacks

end

end Undec.Core.Holant.Complexity.TM2BinaryBoundaryRecord
