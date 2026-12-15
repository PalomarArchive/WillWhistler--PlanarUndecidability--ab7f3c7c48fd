module

public import Undec.Core.Holant.Complexity.BitModel
public import Undec.Core.Holant.Complexity.SizeRelation
public import Undec.Core.Holant.Complexity.TM2.Run
public import Undec.Core.Holant.Encoding.List
public import Undec.Core.Holant.Encoding.Natural

/-!
# Finite machine for the physical length of a framed list

This module defines a finite TM2 which counts the element separators in
Undec.Core.Holant's canonical self-delimiting list encoding.  Element payloads remain
opaque.  The machine scans only the public two-bit framing:

* `0b` is one payload token;
* `10` ends one element and increments the output counter; and
* `11` ends the list.

The output stack itself stores the canonical little-endian binary counter.
Increment follows only its carry prefix and uses a private scratch stack;
the represented count is never used as a loop bound.  Local transition
equations, the exact increment and list runs, bounds, and the standard
polynomial-time endpoint live in subsequent files.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2FramedListLength

open Turing

/-- Semantic operation computed by the framed-list length machine. -/
def lengthValues {α : Type*} (values : List α) : ℕ :=
  values.length

/-- Public input encoding for lists with opaque element payloads. -/
abbrev inputEncoding {α : Type*}
    (encoding : BitEncoding α) :
    BitEncoding (List α) :=
  listBitEncoding encoding

/-- Public output encoding for the binary element count. -/
abbrev outputEncoding : BitEncoding ℕ :=
  natBitEncoding

/-- Input, carry scratch, and in-place binary output stacks. -/
inductive Stack
  | input
  | carry
  | output
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.input, .carry, .output}
  complete stack := by
    cases stack <;> simp

/-- Framing scan and binary-counter phases. -/
inductive Label
  | token
  | payload
  | control
  | increment
  | restore
  deriving DecidableEq

instance : Fintype Label where
  elems :=
    {.token, .payload, .control,
      .increment, .restore}
  complete label := by
    cases label <;> simp

/-- One-bit buffer used for the most recently popped symbol. -/
abbrev State :=
  Option Bool

/-- Count physical element frames into a canonical little-endian output
word.  Each active low-order counter bit is replaced by zero via one
private carry marker; the first inactive bit, or the empty end, becomes
active. -/
abbrev machine : Turing.FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := Label
  main := .token
  σ := State
  initialState := none
  m
    | .token =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.branch (fun state => state.getD false)
              (.goto fun _ => .control)
              (.goto fun _ => .payload))
            .halt)
    | .payload =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.goto fun _ => .token)
            .halt)
    | .control =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.branch (fun state => state.getD false)
              (.load (fun _ => none) .halt)
              (.goto fun _ => .increment))
            .halt)
    | .increment =>
        .pop .output (fun _ value => value)
          (.branch Option.isSome
            (.branch (fun state => state.getD false)
              (.push .carry (fun _ => true)
                (.goto fun _ => .increment))
              (.push .output (fun _ => true)
                (.goto fun _ => .restore)))
            (.push .output (fun _ => true)
              (.goto fun _ => .restore)))
    | .restore =>
        .pop .carry (fun _ value => value)
          (.branch Option.isSome
            (.push .output (fun _ => false)
              (.goto fun _ => .restore))
            (.load (fun _ => none)
              (.goto fun _ => .token)))

/-- Complete three-stack invariant for the length machine. -/
def lengthStacks
    (input carry output : List Bool) :
    ∀ stack : Stack, List (machine.Γ stack)
  | .input => input
  | .carry => carry
  | .output => output

/-- Explicit configuration used throughout the local and recursive
audits. -/
def cfg
    (label : Label)
    (buffer : State)
    (input carry output : List Bool) :
    machine.Cfg where
  l := some label
  var := buffer
  stk := lengthStacks input carry output

end Undec.Core.Holant.Complexity.TM2FramedListLength
