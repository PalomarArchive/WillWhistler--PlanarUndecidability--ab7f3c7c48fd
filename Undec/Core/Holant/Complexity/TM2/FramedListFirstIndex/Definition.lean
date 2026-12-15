module

public import Undec.Core.Holant.Complexity.BitModel
public import Undec.Core.Holant.Complexity.SizeRelation
public import Undec.Core.Holant.Complexity.TM2.Run
public import Undec.Core.Holant.Encoding.List
public import Undec.Core.Holant.Encoding.Natural
public import Undec.Core.Holant.Encoding.Product

/-!
# Finite machine for first occurrence in a framed word list

This module fixes the raw-word semantic contract, exact public encodings,
and finite TM2 layout.  The target word is parsed once.  Each physical list
payload is captured and compared in reverse order while the target is
restored after a mismatch.  One canonical binary counter increment occurs
per nonmatching physical frame.

The remaining public suffix is explicitly discarded after a match, so both
success and absence reach the literal standard halt with no hidden input.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2FramedListFirstIndex

open Turing

/-- First occurrence of an arbitrary target word, defaulting to physical
list length when absent. -/
def firstIndexWords
    (input : List Bool × List (List Bool)) : ℕ :=
  input.2.idxOf input.1

/-- Canonical product of a raw target word and a framed list of raw words. -/
abbrev inputEncoding :
    BitEncoding (List Bool × List (List Bool)) :=
  prodBitEncoding bitstringEncoding
    (listBitEncoding bitstringEncoding)

/-- Canonical binary output index. -/
abbrev outputEncoding : BitEncoding ℕ :=
  natBitEncoding

/-- Public input, retained/restoration target storage, current element,
counter carry, and public output. -/
inductive Stack
  | input
  | targetReverse
  | targetRestore
  | elementReverse
  | carry
  | output
  deriving DecidableEq

instance : Fintype Stack where
  elems :=
    {.input, .targetReverse, .targetRestore,
      .elementReverse, .carry, .output}
  complete stack := by
    cases stack <;> simp

/-- Product parsing, framed scanning, equality, restoration, increment, and
terminal cleanup phases. -/
inductive Label
  | targetToken
  | targetPayload
  | listToken
  | listPayload
  | listControl
  | compareElement
  | compareTarget
  | drainElement
  | drainTarget
  | restoreTarget
  | increment
  | restoreCarry
  | cleanupTarget
  | cleanupMatchedTarget
  | discardInput
  deriving DecidableEq

instance : Fintype Label where
  elems :=
    {.targetToken, .targetPayload,
      .listToken, .listPayload, .listControl,
      .compareElement, .compareTarget,
      .drainElement, .drainTarget, .restoreTarget,
      .increment, .restoreCarry,
      .cleanupTarget, .cleanupMatchedTarget,
      .discardInput}
  complete label := by
    cases label <;> simp

/-- Finite control stores the two current comparison bits and whether all
previous paired bits were equal. -/
structure State where
  element : Option Bool
  target : Option Bool
  equal : Bool
  deriving DecidableEq, Fintype

/-- Canonical finite-control state at parse and comparison boundaries. -/
def initialState : State where
  element := none
  target := none
  equal := true

/-- Record a bit popped from public input or current-element storage. -/
def storeElement
    (state : State) (value : Option Bool) : State :=
  {state with element := value}

/-- Record a bit popped from retained target storage. -/
def storeTarget
    (state : State) (value : Option Bool) : State :=
  {state with target := value}

/-- Incorporate one paired-bit comparison and clear both buffers. -/
def advanceEquality
    (state : State) : State where
  element := none
  target := none
  equal :=
    state.equal &&
      decide
        (state.element.getD false =
          state.target.getD false)

/-- Finite first-index machine. -/
abbrev machine : Turing.FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := Label
  main := .targetToken
  σ := State
  initialState := initialState
  m
    | .targetToken =>
        .pop .input storeElement
          (.branch (fun state => state.element.isSome)
            (.branch
              (fun state => state.element.getD false)
              (.load (fun _ => initialState)
                (.goto fun _ => .listToken))
              (.goto fun _ => .targetPayload))
            .halt)
    | .targetPayload =>
        .pop .input storeElement
          (.branch (fun state => state.element.isSome)
            (.push .targetReverse
              (fun state => state.element.getD false)
              (.goto fun _ => .targetToken))
            .halt)
    | .listToken =>
        .pop .input storeElement
          (.branch (fun state => state.element.isSome)
            (.branch
              (fun state => state.element.getD false)
              (.goto fun _ => .listControl)
              (.goto fun _ => .listPayload))
            .halt)
    | .listPayload =>
        .pop .input storeElement
          (.branch (fun state => state.element.isSome)
            (.push .elementReverse
              (fun state => state.element.getD false)
              (.goto fun _ => .listToken))
            .halt)
    | .listControl =>
        .pop .input storeElement
          (.branch (fun state => state.element.isSome)
            (.branch
              (fun state => state.element.getD false)
              (.goto fun _ => .cleanupTarget)
              (.load (fun _ => initialState)
                (.goto fun _ => .compareElement)))
            .halt)
    | .compareElement =>
        .pop .elementReverse storeElement
          (.branch (fun state => state.element.isSome)
            (.goto fun _ => .compareTarget)
            (.peek .targetReverse storeTarget
              (.branch (fun state => state.target.isSome)
                (.goto fun _ => .drainTarget)
                (.branch (fun state => state.equal)
                  (.goto fun _ => .cleanupMatchedTarget)
                  (.goto fun _ => .restoreTarget)))))
    | .compareTarget =>
        .pop .targetReverse storeTarget
          (.branch (fun state => state.target.isSome)
            (.push .targetRestore
              (fun state => state.target.getD false)
              (.load advanceEquality
                (.goto fun _ => .compareElement)))
            (.goto fun _ => .drainElement))
    | .drainElement =>
        .pop .elementReverse storeElement
          (.branch (fun state => state.element.isSome)
            (.goto fun _ => .drainElement)
            (.goto fun _ => .restoreTarget))
    | .drainTarget =>
        .pop .targetReverse storeTarget
          (.branch (fun state => state.target.isSome)
            (.push .targetRestore
              (fun state => state.target.getD false)
              (.goto fun _ => .drainTarget))
            (.goto fun _ => .restoreTarget))
    | .restoreTarget =>
        .pop .targetRestore storeTarget
          (.branch (fun state => state.target.isSome)
            (.push .targetReverse
              (fun state => state.target.getD false)
              (.goto fun _ => .restoreTarget))
            (.goto fun _ => .increment))
    | .increment =>
        .pop .output storeElement
          (.branch (fun state => state.element.isSome)
            (.branch
              (fun state => state.element.getD false)
              (.push .carry (fun _ => true)
                (.goto fun _ => .increment))
              (.push .output (fun _ => true)
                (.goto fun _ => .restoreCarry)))
            (.push .output (fun _ => true)
              (.goto fun _ => .restoreCarry)))
    | .restoreCarry =>
        .pop .carry storeElement
          (.branch (fun state => state.element.isSome)
            (.push .output (fun _ => false)
              (.goto fun _ => .restoreCarry))
            (.load (fun _ => initialState)
              (.goto fun _ => .listToken)))
    | .cleanupTarget =>
        .pop .targetReverse storeTarget
          (.branch (fun state => state.target.isSome)
            (.goto fun _ => .cleanupTarget)
            (.load (fun _ => initialState) .halt))
    | .cleanupMatchedTarget =>
        .pop .targetRestore storeTarget
          (.branch (fun state => state.target.isSome)
            (.goto fun _ => .cleanupMatchedTarget)
            (.goto fun _ => .discardInput))
    | .discardInput =>
        .pop .input storeElement
          (.branch (fun state => state.element.isSome)
            (.goto fun _ => .discardInput)
            (.load (fun _ => initialState) .halt))

/-- Complete six-stack invariant. -/
def firstIndexStacks
    (input targetReverse targetRestore elementReverse carry output :
      List Bool) :
    ∀ stack : Stack, List (machine.Γ stack)
  | .input => input
  | .targetReverse => targetReverse
  | .targetRestore => targetRestore
  | .elementReverse => elementReverse
  | .carry => carry
  | .output => output

/-- Explicit complete configuration for local and recursive audits. -/
def cfg
    (label : Label)
    (state : State)
    (input targetReverse targetRestore elementReverse carry output :
      List Bool) :
    machine.Cfg where
  l := some label
  var := state
  stk :=
    firstIndexStacks input targetReverse targetRestore
      elementReverse carry output

end Undec.Core.Holant.Complexity.TM2FramedListFirstIndex
