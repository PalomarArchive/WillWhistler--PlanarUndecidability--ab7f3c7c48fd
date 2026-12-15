module

public import Undec.Core.Holant.Complexity.BitModel
public import Undec.Core.Holant.Complexity.TM2.Run
public import Undec.Core.Holant.Encoding.Product

/-!
# Finite machines for opaque product projections

Both machines understand only the self-delimiting frame around a product's
first component.  They never decode either payload.

* `firstMachine` saves the first payload, consumes the second, then emits the
  saved word.
* `secondMachine` discards the first frame and copies the remaining raw word.

The semantic encodings and finite layouts live here.  Exact runs, bounds,
and standard endpoints are separated below.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2ProductProjection

open Turing

/-- Canonical input encoding for both projections. -/
abbrev inputEncoding
    {First Second : Type}
    (firstEncoding : BitEncoding First)
    (secondEncoding : BitEncoding Second) :
    BitEncoding (First × Second) :=
  prodBitEncoding firstEncoding secondEncoding

/-- First projection semantics. -/
def projectFirst {First Second : Type}
    (input : First × Second) : First :=
  input.1

/-- Second projection semantics. -/
def projectSecond {First Second : Type}
    (input : First × Second) : Second :=
  input.2

/-! ## First projection -/

inductive FirstStack
  | input
  | firstReverse
  | output
  deriving DecidableEq

instance : Fintype FirstStack where
  elems := {.input, .firstReverse, .output}
  complete stack := by
    cases stack <;> simp

inductive FirstLabel
  | token
  | payload
  | clearSecond
  | emit
  deriving DecidableEq

instance : Fintype FirstLabel where
  elems := {.token, .payload, .clearSecond, .emit}
  complete label := by
    cases label <;> simp

abbrev FirstState := Option Bool

/-- Opaque first-projection machine. -/
abbrev firstMachine : Turing.FinTM2 where
  K := FirstStack
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := FirstLabel
  main := .token
  σ := FirstState
  initialState := none
  m
    | .token =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.branch (fun state => state.getD false)
              (.goto fun _ => .clearSecond)
              (.goto fun _ => .payload))
            .halt)
    | .payload =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.push .firstReverse
              (fun state => state.getD false)
              (.goto fun _ => .token))
            .halt)
    | .clearSecond =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.goto fun _ => .clearSecond)
            (.goto fun _ => .emit))
    | .emit =>
        .pop .firstReverse (fun _ value => value)
          (.branch Option.isSome
            (.push .output
              (fun state => state.getD false)
              (.goto fun _ => .emit))
            (.load (fun _ => none) .halt))

def firstStacks
    (input firstReverse output : List Bool) :
    ∀ stack : FirstStack,
      List (firstMachine.Γ stack)
  | .input => input
  | .firstReverse => firstReverse
  | .output => output

def firstCfg
    (label : FirstLabel)
    (state : FirstState)
    (input firstReverse output : List Bool) :
    firstMachine.Cfg where
  l := some label
  var := state
  stk := firstStacks input firstReverse output

/-! ## Second projection -/

inductive SecondStack
  | input
  | reverse
  | output
  deriving DecidableEq

instance : Fintype SecondStack where
  elems := {.input, .reverse, .output}
  complete stack := by
    cases stack <;> simp

inductive SecondLabel
  | token
  | payload
  | reverseSecond
  | emit
  deriving DecidableEq

instance : Fintype SecondLabel where
  elems := {.token, .payload, .reverseSecond, .emit}
  complete label := by
    cases label <;> simp

abbrev SecondState := Option Bool

/-- Opaque second-projection machine. -/
abbrev secondMachine : Turing.FinTM2 where
  K := SecondStack
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := SecondLabel
  main := .token
  σ := SecondState
  initialState := none
  m
    | .token =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.branch (fun state => state.getD false)
              (.goto fun _ => .reverseSecond)
              (.goto fun _ => .payload))
            .halt)
    | .payload =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.goto fun _ => .token)
            .halt)
    | .reverseSecond =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.push .reverse
              (fun state => state.getD false)
              (.goto fun _ => .reverseSecond))
            (.goto fun _ => .emit))
    | .emit =>
        .pop .reverse (fun _ value => value)
          (.branch Option.isSome
            (.push .output
              (fun state => state.getD false)
              (.goto fun _ => .emit))
            (.load (fun _ => none) .halt))

def secondStacks
    (input reverse output : List Bool) :
    ∀ stack : SecondStack,
      List (secondMachine.Γ stack)
  | .input => input
  | .reverse => reverse
  | .output => output

def secondCfg
    (label : SecondLabel)
    (state : SecondState)
    (input reverse output : List Bool) :
    secondMachine.Cfg where
  l := some label
  var := state
  stk := secondStacks input reverse output

end Undec.Core.Holant.Complexity.TM2ProductProjection
