module

public import Undec.Core.Holant.Complexity.BitModel
public import Undec.Core.Holant.Complexity.SizeRelation
public import Undec.Core.Holant.Complexity.TM2.Run
public import Undec.Core.Holant.Encoding.List
public import Undec.Core.Holant.Encoding.Product

/-!
# Finite machine for appending self-delimiting lists

This module defines the machine and its complete configuration vocabulary.
The machine treats element payloads opaquely.  On the product encoding of
two framed lists it:

1. parses the doubled first-component product frame into a reverse
   accumulator;
2. removes the first list's final `11` token;
3. pushes the complete second list above that accumulator; and
4. reverses the result onto the public output stack.

Exact local equations, recursive runs, bounds, and the public endpoint live
in subsequent files.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2FramedListAppend

open Turing

/-- Semantic append function in unary product form. -/
def appendValues {α : Type*}
    (values : List α × List α) :
    List α :=
  values.1 ++ values.2

/-- Public product encoding for two semantic lists. -/
abbrev inputEncoding {α : Type*}
    (encoding : BitEncoding α) :
    BitEncoding (List α × List α) :=
  prodBitEncoding
    (listBitEncoding encoding)
    (listBitEncoding encoding)

/-- Public output encoding for the concatenated list. -/
abbrev outputEncoding {α : Type*}
    (encoding : BitEncoding α) :
    BitEncoding (List α) :=
  listBitEncoding encoding

/-- Input, reverse accumulator, and final output stacks. -/
inductive Stack
  | input
  | outputReverse
  | output
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.input, .outputReverse, .output}
  complete stack := by
    cases stack <;> simp

/-- Control phases of the framed-list append machine. -/
inductive Label
  | firstToken
  | firstPayload
  | dropFinishOne
  | dropFinishTwo
  | second
  | emit
  deriving DecidableEq

instance : Fintype Label where
  elems :=
    {.firstToken, .firstPayload,
      .dropFinishOne, .dropFinishTwo,
      .second, .emit}
  complete label := by
    cases label <;> simp

/-- One-bit finite buffer overwritten before every read. -/
abbrev State :=
  Option Bool

/-- Append two framed semantic lists without inspecting an element payload.
Canonical runs contain the two first-list finish bits required by the two
drop phases. -/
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
              (.goto fun _ => .dropFinishOne)
              (.goto fun _ => .firstPayload))
            .halt)
    | .firstPayload =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.push .outputReverse
              (fun state => state.getD false)
              (.goto fun _ => .firstToken))
            .halt)
    | .dropFinishOne =>
        .pop .outputReverse (fun _ value => value)
          (.goto fun _ => .dropFinishTwo)
    | .dropFinishTwo =>
        .pop .outputReverse (fun _ value => value)
          (.goto fun _ => .second)
    | .second =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.push .outputReverse
              (fun state => state.getD false)
              (.goto fun _ => .second))
            (.goto fun _ => .emit))
    | .emit =>
        .pop .outputReverse (fun _ value => value)
          (.branch Option.isSome
            (.push .output
              (fun state => state.getD false)
              (.goto fun _ => .emit))
            (.load (fun _ => none) .halt))

/-- Complete three-stack invariant. -/
def appendStacks
    (input outputReverse output : List Bool) :
    ∀ stack : Stack, List (machine.Γ stack)
  | .input => input
  | .outputReverse => outputReverse
  | .output => output

/-- Explicit machine configuration used by every local and recursive
audit. -/
def cfg
    (label : Label)
    (buffer : State)
    (input outputReverse output : List Bool) :
    machine.Cfg where
  l := some label
  var := buffer
  stk := appendStacks input outputReverse output

end Undec.Core.Holant.Complexity.TM2FramedListAppend
