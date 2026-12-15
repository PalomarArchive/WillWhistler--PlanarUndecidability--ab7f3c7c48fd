module

public import Undec.Core.Holant.Complexity.BitModel
public import Undec.Core.Holant.Complexity.TM2.Run
public import Undec.Core.Holant.Encoding.Product

/-!
# Finite machine for opaque product duplication

This module defines a finite Boolean-stack machine which copies one
arbitrarily encoded payload into both components of the project's
self-delimiting product encoding. The machine treats the payload as an
opaque bitstring and never invokes its decoder.

Local transitions, the exact complete run, and the standard polynomial-time
endpoint are separated into subsequent modules.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2ProductDuplicate

open Turing

/-- Input encoding for opaque duplication. -/
abbrev inputEncoding
    {α : Type} (encoding : BitEncoding α) :
    BitEncoding α :=
  encoding

/-- Output encoding containing two copies of the source value. -/
abbrev outputEncoding
    {α : Type} (encoding : BitEncoding α) :
    BitEncoding (α × α) :=
  prodBitEncoding encoding encoding

/-- Semantic diagonal map. -/
def duplicate {α : Type} (value : α) : α × α :=
  (value, value)

/-- Machine stacks for source input, two reversed copies, and output. -/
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

/-- Four physical phases of opaque duplication. -/
inductive Label
  | scan
  | emitSecond
  | delimiter
  | emitFirst
  deriving DecidableEq

instance : Fintype Label where
  elems := {.scan, .emitSecond, .delimiter, .emitFirst}
  complete label := by
    cases label <;> simp

/-- One-bit finite-control buffer. -/
abbrev State :=
  Option Bool

/-- Finite opaque-duplication machine. -/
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
            (.push .firstReverse
              (fun state => state.getD false)
              (.push .secondReverse
                (fun state => state.getD false)
                (.goto fun _ => .scan)))
            (.goto fun _ => .emitSecond))
    | .emitSecond =>
        .pop .secondReverse (fun _ value => value)
          (.branch Option.isSome
            (.push .output
              (fun state => state.getD false)
              (.goto fun _ => .emitSecond))
            (.goto fun _ => .delimiter))
    | .delimiter =>
        .push .output (fun _ => true)
          (.goto fun _ => .emitFirst)
    | .emitFirst =>
        .pop .firstReverse (fun _ value => value)
          (.branch Option.isSome
            (.push .output
              (fun state => state.getD false)
              (.push .output (fun _ => false)
                (.goto fun _ => .emitFirst)))
            (.load (fun _ => none) .halt))

/-- Complete stack invariant for every duplication phase. -/
def duplicateStacks
    (input firstReverse secondReverse output :
      List Bool) :
    ∀ stack : Stack, List (machine.Γ stack)
  | .input => input
  | .firstReverse => firstReverse
  | .secondReverse => secondReverse
  | .output => output

/-- Configuration constructor exposing all physical words. -/
def duplicateCfg
    (label : Label)
    (state : State)
    (input firstReverse secondReverse output :
      List Bool) :
    machine.Cfg where
  l := some label
  var := state
  stk :=
    duplicateStacks input firstReverse
      secondReverse output

end Undec.Core.Holant.Complexity.TM2ProductDuplicate
