module

public import Undec.Core.Holant.Complexity.BitModel
public import Undec.Core.Holant.Complexity.TM2.Run
public import Undec.Core.Holant.Encoding.Product

/-!
# Finite machine for opaque product exchange

This module defines a finite Boolean-stack machine which transforms the
self-delimiting representation of `(first, second)` into that of
`(second, first)`. Both component payloads are opaque; only the first-frame
delimiter is interpreted.

Local transitions, the exact complete run, and the standard endpoint are
separate modules.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2ProductSwap

open Turing

/-- Canonical input encoding for opaque product exchange. -/
abbrev inputEncoding
    {First Second : Type}
    (firstEncoding : BitEncoding First)
    (secondEncoding : BitEncoding Second) :
    BitEncoding (First × Second) :=
  prodBitEncoding firstEncoding secondEncoding

/-- Canonical output encoding with component order exchanged. -/
abbrev outputEncoding
    {First Second : Type}
    (firstEncoding : BitEncoding First)
    (secondEncoding : BitEncoding Second) :
    BitEncoding (Second × First) :=
  prodBitEncoding secondEncoding firstEncoding

/-- Semantic product exchange. -/
def swap {First Second : Type}
    (input : First × Second) : Second × First :=
  (input.2, input.1)

/-- Machine stacks for the public input, two reversed payloads, and output. -/
inductive Stack
  | input
  | firstReverse
  | secondReverse
  | output
  deriving DecidableEq

instance : Fintype Stack where
  elems :=
    {.input, .firstReverse, .secondReverse, .output}
  complete stack := by
    cases stack <;> simp

/-- Physical phases of product exchange. -/
inductive Label
  | firstToken
  | firstPayload
  | scanSecond
  | emitFirst
  | delimiter
  | emitSecond
  deriving DecidableEq

instance : Fintype Label where
  elems :=
    {.firstToken, .firstPayload, .scanSecond,
      .emitFirst, .delimiter, .emitSecond}
  complete label := by
    cases label <;> simp

/-- One-bit finite-control buffer. -/
abbrev State :=
  Option Bool

/-- Finite opaque product-exchange machine. -/
abbrev machine : Turing.FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := Label
  main := .firstToken
  σ := State
  initialState := none
  m
    | .firstToken =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.branch (fun state => state.getD false)
              (.goto fun _ => .scanSecond)
              (.goto fun _ => .firstPayload))
            .halt)
    | .firstPayload =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.push .firstReverse
              (fun state => state.getD false)
              (.goto fun _ => .firstToken))
            .halt)
    | .scanSecond =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.push .secondReverse
              (fun state => state.getD false)
              (.goto fun _ => .scanSecond))
            (.goto fun _ => .emitFirst))
    | .emitFirst =>
        .pop .firstReverse (fun _ value => value)
          (.branch Option.isSome
            (.push .output
              (fun state => state.getD false)
              (.goto fun _ => .emitFirst))
            (.goto fun _ => .delimiter))
    | .delimiter =>
        .push .output (fun _ => true)
          (.goto fun _ => .emitSecond)
    | .emitSecond =>
        .pop .secondReverse (fun _ value => value)
          (.branch Option.isSome
            (.push .output
              (fun state => state.getD false)
              (.push .output (fun _ => false)
                (.goto fun _ => .emitSecond)))
            (.load (fun _ => none) .halt))

/-- Complete stack invariant for product exchange. -/
def swapStacks
    (input firstReverse secondReverse output :
      List Bool) :
    ∀ stack : Stack, List (machine.Γ stack)
  | .input => input
  | .firstReverse => firstReverse
  | .secondReverse => secondReverse
  | .output => output

/-- Configuration constructor exposing all physical words. -/
def swapCfg
    (label : Label)
    (state : State)
    (input firstReverse secondReverse output :
      List Bool) :
    machine.Cfg where
  l := some label
  var := state
  stk :=
    swapStacks input firstReverse secondReverse output

end Undec.Core.Holant.Complexity.TM2ProductSwap
