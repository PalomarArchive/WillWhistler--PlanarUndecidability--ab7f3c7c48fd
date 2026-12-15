module

public import Undec.Core.Holant.Complexity.BitModel
public import Undec.Core.Holant.Complexity.TM2.Run
public import Undec.Core.Holant.Encoding.List

/-!
# Finite machine for an opaque framed-list singleton

This module defines a finite Boolean-stack machine which wraps one arbitrary
encoded payload as the sole element of Undec.Core.Holant's self-delimiting list format.
The payload is treated opaquely; the machine only inserts the fixed framing
tokens.

Exact runs and the standard endpoint are separate modules.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2FramedListSingleton

open Turing

/-- Public input encoding for singleton construction. -/
abbrev inputEncoding
    {α : Type} (encoding : BitEncoding α) :
    BitEncoding α :=
  encoding

/-- Public framed-list output encoding. -/
abbrev outputEncoding
    {α : Type} (encoding : BitEncoding α) :
    BitEncoding (List α) :=
  listBitEncoding encoding

/-- Semantic singleton construction. -/
def singleton {α : Type} (value : α) : List α :=
  [value]

/-- Machine stacks for input, reversed payload, and output. -/
inductive Stack
  | input
  | reverse
  | output
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.input, .reverse, .output}
  complete stack := by
    cases stack <;> simp

/-- Physical phases of singleton framing. -/
inductive Label
  | scan
  | suffix
  | emit
  deriving DecidableEq

instance : Fintype Label where
  elems := {.scan, .suffix, .emit}
  complete label := by
    cases label <;> simp

/-- One-bit finite-control buffer. -/
abbrev State :=
  Option Bool

/-- Finite opaque singleton-framing machine. -/
abbrev machine : Turing.FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := Label
  main := .scan
  σ := State
  initialState := none
  m
    | .scan =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.push .reverse
              (fun state => state.getD false)
              (.goto fun _ => .scan))
            (.goto fun _ => .suffix))
    | .suffix =>
        .push .output (fun _ => true)
          (.push .output (fun _ => true)
            (.push .output (fun _ => false)
              (.push .output (fun _ => true)
                (.goto fun _ => .emit))))
    | .emit =>
        .pop .reverse (fun _ value => value)
          (.branch Option.isSome
            (.push .output
              (fun state => state.getD false)
              (.push .output (fun _ => false)
                (.goto fun _ => .emit)))
            (.load (fun _ => none) .halt))

/-- Complete stack invariant for singleton framing. -/
def singletonStacks
    (input reverse output : List Bool) :
    ∀ stack : Stack, List (machine.Γ stack)
  | .input => input
  | .reverse => reverse
  | .output => output

/-- Configuration constructor exposing all physical words. -/
def singletonCfg
    (label : Label)
    (state : State)
    (input reverse output : List Bool) :
    machine.Cfg where
  l := some label
  var := state
  stk := singletonStacks input reverse output

end Undec.Core.Holant.Complexity.TM2FramedListSingleton
