module

public import Undec.Core.Holant.Complexity.BitModel
public import Undec.Core.Holant.Complexity.SizeRelation
public import Undec.Core.Holant.Complexity.TM2.Run
public import Undec.Core.Holant.Encoding.List
public import Undec.Core.Holant.Encoding.Natural
public import Undec.Core.Holant.Encoding.Product

/-!
# Finite machine for bounded framed-list selection and erasure

This module defines the semantic contract, exact encodings, and finite TM2
layout for a one-pass list operation:

```text
(index, values) ↦ (values[index]?, values.eraseIdx index).
```

The requested index is canonically binary encoded.  The machine parses it
once, then scans the self-delimiting list to its physical `11` terminator.
For each skipped physical frame it decrements the retained index once by a
little-endian borrow scan.  Consequently an arbitrarily large out-of-range
index cannot determine the number of outer iterations.

The selected payload is returned through `Option`; this keeps the client
generic and lets an application choose its own default in a separate
representation bridge.  The output list preserves the order and literal
encoding of every retained element.  Local transitions, predecessor
semantics, exact runs, bounds, and endpoint live in subsequent files.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2FramedListSelectErase

open Turing

/-- Select an optional element and erase the same physical position when
it exists. -/
def selectEraseValues {α : Type*}
    (input : ℕ × List α) :
    Option α × List α :=
  (input.2[input.1]?, input.2.eraseIdx input.1)

/-- Canonical product of a binary index and a framed semantic list. -/
abbrev inputEncoding {α : Type*}
    (encoding : BitEncoding α) :
    BitEncoding (ℕ × List α) :=
  prodBitEncoding natBitEncoding
    (listBitEncoding encoding)

/-- Canonical product of an optional selected element and the erased
framed list. -/
abbrev outputEncoding {α : Type*}
    (encoding : BitEncoding α) :
    BitEncoding (Option α × List α) :=
  prodBitEncoding
    (optionBitEncoding encoding)
    (listBitEncoding encoding)

/-- Public input, retained index, borrow storage, selected/erased reverse
storage, and final output. -/
inductive Stack
  | input
  | indexReverse
  | index
  | borrow
  | selectedReverse
  | erasedReverse
  | output
  deriving DecidableEq

instance : Fintype Stack where
  elems :=
    {.input, .indexReverse, .index, .borrow,
      .selectedReverse, .erasedReverse, .output}
  complete stack := by
    cases stack <;> simp

/-- Product parsing, bounded list scanning, in-place predecessor, and final
product emission phases. -/
inductive Label
  | indexToken
  | indexPayload
  | restoreIndex
  | listStart
  | takeToken
  | takePayload
  | takeControl
  | keepToken
  | keepPayload
  | keepControl
  | copyToken
  | copyPayload
  | copyControl
  | decrement
  | decrementTop
  | restoreBorrow
  | beginNone
  | beginSome
  | clearIndex
  | emitErased
  | emitSelected
  deriving DecidableEq

instance : Fintype Label where
  elems :=
    {.indexToken, .indexPayload, .restoreIndex,
      .listStart,
      .takeToken, .takePayload, .takeControl,
      .keepToken, .keepPayload, .keepControl,
      .copyToken, .copyPayload, .copyControl,
      .decrement, .decrementTop, .restoreBorrow,
      .beginNone, .beginSome,
      .clearIndex,
      .emitErased, .emitSelected}
  complete label := by
    cases label <;> simp

/-- One-bit buffer used for the most recently popped or peeked symbol. -/
abbrev State :=
  Option Bool

/-- One-pass bounded select/erase machine.  The `keep` branch is used
while the retained index is positive; the first zero-index frame is
captured by the `take` branch; the remaining suffix is copied without
further arithmetic. -/
abbrev machine : Turing.FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := Label
  main := .indexToken
  σ := State
  initialState := none
  m
    | .indexToken =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.branch (fun state => state.getD false)
              (.goto fun _ => .restoreIndex)
              (.goto fun _ => .indexPayload))
            .halt)
    | .indexPayload =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.push .indexReverse
              (fun state => state.getD false)
              (.goto fun _ => .indexToken))
            .halt)
    | .restoreIndex =>
        .pop .indexReverse (fun _ value => value)
          (.branch Option.isSome
            (.push .index
              (fun state => state.getD false)
              (.goto fun _ => .restoreIndex))
            (.goto fun _ => .listStart))
    | .listStart =>
        .peek .index (fun _ value => value)
          (.branch Option.isSome
            (.goto fun _ => .keepToken)
            (.push .selectedReverse (fun _ => true)
              (.goto fun _ => .takeToken)))
    | .takeToken =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.branch (fun state => state.getD false)
              (.goto fun _ => .takeControl)
              (.goto fun _ => .takePayload))
            .halt)
    | .takePayload =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.push .selectedReverse
              (fun state => state.getD false)
              (.goto fun _ => .takeToken))
            .halt)
    | .takeControl =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.branch (fun state => state.getD false)
              (.pop .selectedReverse
                (fun _ value => value)
                (.goto fun _ => .beginNone))
              (.goto fun _ => .copyToken))
            .halt)
    | .keepToken =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.branch (fun state => state.getD false)
              (.goto fun _ => .keepControl)
              (.push .erasedReverse (fun _ => false)
                (.goto fun _ => .keepPayload)))
            .halt)
    | .keepPayload =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.push .erasedReverse
              (fun state => state.getD false)
              (.goto fun _ => .keepToken))
            .halt)
    | .keepControl =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.branch (fun state => state.getD false)
              (.goto fun _ => .beginNone)
              (.push .erasedReverse (fun _ => true)
                (.push .erasedReverse (fun _ => false)
                  (.goto fun _ => .decrement))))
            .halt)
    | .copyToken =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.branch (fun state => state.getD false)
              (.goto fun _ => .copyControl)
              (.push .erasedReverse (fun _ => false)
                (.goto fun _ => .copyPayload)))
            .halt)
    | .copyPayload =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.push .erasedReverse
              (fun state => state.getD false)
              (.goto fun _ => .copyToken))
            .halt)
    | .copyControl =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.branch (fun state => state.getD false)
              (.goto fun _ => .beginSome)
              (.push .erasedReverse (fun _ => true)
                (.push .erasedReverse (fun _ => false)
                  (.goto fun _ => .copyToken))))
            .halt)
    | .decrement =>
        .pop .index (fun _ value => value)
          (.branch Option.isSome
            (.branch (fun state => state.getD false)
              (.goto fun _ => .decrementTop)
              (.push .borrow (fun _ => true)
                (.goto fun _ => .decrement)))
            (.goto fun _ => .restoreBorrow))
    | .decrementTop =>
        .peek .index (fun _ value => value)
          (.branch Option.isSome
            (.push .index (fun _ => false)
              (.goto fun _ => .restoreBorrow))
            (.goto fun _ => .restoreBorrow))
    | .restoreBorrow =>
        .pop .borrow (fun _ value => value)
          (.branch Option.isSome
            (.push .index (fun _ => true)
              (.goto fun _ => .restoreBorrow))
            (.goto fun _ => .listStart))
    | .beginNone =>
        .push .selectedReverse (fun _ => false)
          (.push .output (fun _ => true)
            (.push .output (fun _ => true)
              (.goto fun _ => .clearIndex)))
    | .beginSome =>
        .push .output (fun _ => true)
          (.push .output (fun _ => true)
            (.goto fun _ => .clearIndex))
    | .clearIndex =>
        .pop .index (fun _ value => value)
          (.branch Option.isSome
            (.goto fun _ => .clearIndex)
            (.goto fun _ => .emitErased))
    | .emitErased =>
        .pop .erasedReverse (fun _ value => value)
          (.branch Option.isSome
            (.push .output
              (fun state => state.getD false)
              (.goto fun _ => .emitErased))
            (.push .output (fun _ => true)
              (.goto fun _ => .emitSelected)))
    | .emitSelected =>
        .pop .selectedReverse (fun _ value => value)
          (.branch Option.isSome
            (.push .output
              (fun state => state.getD false)
              (.push .output (fun _ => false)
                (.goto fun _ => .emitSelected)))
            (.load (fun _ => none) .halt))

/-- Complete seven-stack invariant. -/
def selectEraseStacks
    (input indexReverse index borrow selectedReverse
      erasedReverse output : List Bool) :
    ∀ stack : Stack, List (machine.Γ stack)
  | .input => input
  | .indexReverse => indexReverse
  | .index => index
  | .borrow => borrow
  | .selectedReverse => selectedReverse
  | .erasedReverse => erasedReverse
  | .output => output

/-- Explicit complete configuration used by all local and recursive
audits. -/
def cfg
    (label : Label)
    (buffer : State)
    (input indexReverse index borrow selectedReverse
      erasedReverse output : List Bool) :
    machine.Cfg where
  l := some label
  var := buffer
  stk :=
    selectEraseStacks input indexReverse index borrow
      selectedReverse erasedReverse output

end Undec.Core.Holant.Complexity.TM2FramedListSelectErase
