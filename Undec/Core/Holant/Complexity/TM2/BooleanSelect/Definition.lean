module

public import Undec.Core.Holant.Complexity.BitModel
public import Undec.Core.Holant.Complexity.TM2.Run
public import Undec.Core.Holant.Encoding.Product

/-!
# Finite machine for Boolean selection between opaque values

For an arbitrary payload encoding, this machine computes

```text
(condition, (whenTrue, whenFalse)) ↦
  if condition then whenTrue else whenFalse.
```

The machine understands only the fixed Boolean frame and the
self-delimiting frame of the first candidate. Neither candidate payload is
decoded.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BooleanSelect

open Turing

/-- Canonical nested-product input encoding. -/
abbrev inputEncoding
    {α : Type} (encoding : BitEncoding α) :
    BitEncoding (Bool × (α × α)) :=
  prodBitEncoding boolBitEncoding
    (prodBitEncoding encoding encoding)

/-- Semantic Boolean selection. -/
def select {α : Type}
    (input : Bool × (α × α)) : α :=
  if input.1 then input.2.1 else input.2.2

/-- Public input, private reversal storage, and public output. -/
inductive Stack
  | input
  | reverse
  | output
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.input, .reverse, .output}
  complete stack := by
    cases stack <;> simp

/-- Fixed-prefix parsing, two projection routes, and their shared emitter. -/
inductive Label
  | marker
  | condition
  | outerDelimiterTrue
  | outerDelimiterFalse
  | trueToken
  | truePayload
  | trueClearSecond
  | falseToken
  | falsePayload
  | falseReverseSecond
  | emit
  deriving DecidableEq

instance : Fintype Label where
  elems :=
    {.marker, .condition, .outerDelimiterTrue,
      .outerDelimiterFalse, .trueToken, .truePayload,
      .trueClearSecond, .falseToken, .falsePayload,
      .falseReverseSecond, .emit}
  complete label := by
    cases label <;> simp

/-- One-bit finite-control buffer. -/
abbrev State :=
  Option Bool

/-- Opaque Boolean-selection machine. -/
abbrev machine : Turing.FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := Label
  main := .marker
  σ := State
  initialState := none
  m
    | .marker =>
        .pop .input (fun _ value => value)
          (.goto fun _ => .condition)
    | .condition =>
        .pop .input (fun _ value => value)
          (.branch (fun state => state.getD false)
            (.goto fun _ => .outerDelimiterTrue)
            (.goto fun _ => .outerDelimiterFalse))
    | .outerDelimiterTrue =>
        .pop .input (fun _ value => value)
          (.goto fun _ => .trueToken)
    | .outerDelimiterFalse =>
        .pop .input (fun _ value => value)
          (.goto fun _ => .falseToken)
    | .trueToken =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.branch (fun state => state.getD false)
              (.goto fun _ => .trueClearSecond)
              (.goto fun _ => .truePayload))
            .halt)
    | .truePayload =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.push .reverse
              (fun state => state.getD false)
              (.goto fun _ => .trueToken))
            .halt)
    | .trueClearSecond =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.goto fun _ => .trueClearSecond)
            (.goto fun _ => .emit))
    | .falseToken =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.branch (fun state => state.getD false)
              (.goto fun _ => .falseReverseSecond)
              (.goto fun _ => .falsePayload))
            .halt)
    | .falsePayload =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.goto fun _ => .falseToken)
            .halt)
    | .falseReverseSecond =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.push .reverse
              (fun state => state.getD false)
              (.goto fun _ => .falseReverseSecond))
            (.goto fun _ => .emit))
    | .emit =>
        .pop .reverse (fun _ value => value)
          (.branch Option.isSome
            (.push .output
              (fun state => state.getD false)
              (.goto fun _ => .emit))
            (.load (fun _ => none) .halt))

/-- Complete stack invariant for both selection routes. -/
def selectStacks
    (input reverse output : List Bool) :
    ∀ stack : Stack, List (machine.Γ stack)
  | .input => input
  | .reverse => reverse
  | .output => output

/-- Configuration constructor exposing all physical words. -/
def selectCfg
    (label : Label)
    (state : State)
    (input reverse output : List Bool) :
    machine.Cfg where
  l := some label
  var := state
  stk := selectStacks input reverse output

end Undec.Core.Holant.Complexity.TM2BooleanSelect
