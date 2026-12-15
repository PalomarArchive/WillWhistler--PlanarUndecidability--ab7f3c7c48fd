module

public import Undec.Core.Holant.Complexity.TM2.Run
public import Undec.Core.Holant.Encoding.NaturalAddition
public import Undec.Core.Holant.Encoding.Product

/-!
# Parity-selected attachment-shift preparation machine

Raw disjoint union retains two offsets while traversing the second
attachment row.  Before invoking binary addition on one entry, it must
select the vertex offset for an even attachment tag and the boundary offset
for an odd tag, double that offset, and pair it with the original entry.

This module defines the representation-level preparation

```lean
((vertexOffset, boundaryOffset), entry)
  ↦ (false :: selectedOffset, entry)
```

on arbitrary little-endian Boolean words.  The leading `false` doubles the
selected raw value; the later addition machine canonicalises the result.

Only finite-machine syntax and configuration vocabulary live here.  Local
steps, recursive runs, polynomial bounds, composition with addition, and
canonical-natural semantics are split into subsequent modules.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryAttachmentShift

open Turing

/-- Two arbitrary little-endian offset words. -/
abbrev OffsetWords :=
  List Bool × List Bool

/-- One pair of offsets together with one arbitrary attachment word. -/
abbrev InputWords :=
  OffsetWords × List Bool

/-- Self-delimiting representation of the two retained offsets. -/
abbrev offsetEncoding : BitEncoding OffsetWords :=
  prodBitEncoding bitstringEncoding bitstringEncoding

/-- Nested product representation consumed by the preparation machine. -/
abbrev inputEncoding : BitEncoding InputWords :=
  prodBitEncoding offsetEncoding bitstringEncoding

/-- Product representation emitted for the binary-addition client. -/
abbrev additionInputEncoding :
    BitEncoding (List Bool × List Bool) :=
  prodBitEncoding bitstringEncoding bitstringEncoding

/-- Select the vertex offset for an empty/even entry and the boundary
offset for an odd entry. -/
def selectedOffset
    (words : InputWords) : List Bool :=
  if words.2.head?.getD false then
    words.1.2
  else
    words.1.1

/-- Prepare the exact two-word input consumed by binary addition. -/
def prepareWords
    (words : InputWords) :
    List Bool × List Bool :=
  (false :: selectedOffset words, words.2)

/-- Work stacks for nested parsing, parity routing, and output assembly. -/
inductive Stack
  | input
  | packedReverse
  | packed
  | vertexReverse
  | boundaryReverse
  | entryReverse
  | output
  deriving DecidableEq

instance : Fintype Stack where
  elems :=
    {.input, .packedReverse, .packed,
      .vertexReverse, .boundaryReverse,
      .entryReverse, .output}
  complete stack := by
    cases stack <;> simp

/-- Finite caller phases.  Vertex and boundary routes are separate labels,
so the selected offset is visible to the audit without a hidden flag. -/
inductive Label
  | outerToken
  | outerPayload
  | restorePacked
  | innerToken
  | innerPayload
  | moveBoundary
  | entryHead
  | moveEntryVertex
  | moveEntryBoundary
  | restoreEntryVertex
  | restoreEntryBoundary
  | emitVertex
  | emitBoundary
  | dropVertex
  | dropBoundary
  deriving DecidableEq

instance : Fintype Label where
  elems :=
    {.outerToken, .outerPayload, .restorePacked,
      .innerToken, .innerPayload, .moveBoundary,
      .entryHead, .moveEntryVertex,
      .moveEntryBoundary, .restoreEntryVertex,
      .restoreEntryBoundary, .emitVertex,
      .emitBoundary, .dropVertex, .dropBoundary}
  complete label := by
    cases label <;> simp

/-- Every stack stores an external Boolean. -/
abbrev Alphabet (_ : Stack) : Type :=
  Bool

/-- One popped Boolean is buffered in finite control. -/
abbrev State :=
  Option Bool

/-- Replace the finite-control buffer. -/
def store
    (_ : State)
    (value : Option Bool) :
    State :=
  value

/-- Complete finite program for preparation. -/
def program :
    Label →
      Turing.TM2.Stmt Alphabet Label State
  | .outerToken =>
      .pop .input store
        (.branch Option.isSome
          (.branch (fun state => state.getD false)
            (.goto fun _ => .restorePacked)
            (.goto fun _ => .outerPayload))
          .halt)
  | .outerPayload =>
      .pop .input store
        (.branch Option.isSome
          (.push .packedReverse
            (fun state => state.getD false)
            (.goto fun _ => .outerToken))
          .halt)
  | .restorePacked =>
      .pop .packedReverse store
        (.branch Option.isSome
          (.push .packed
            (fun state => state.getD false)
            (.goto fun _ => .restorePacked))
          (.goto fun _ => .innerToken))
  | .innerToken =>
      .pop .packed store
        (.branch Option.isSome
          (.branch (fun state => state.getD false)
            (.goto fun _ => .moveBoundary)
            (.goto fun _ => .innerPayload))
          .halt)
  | .innerPayload =>
      .pop .packed store
        (.branch Option.isSome
          (.push .vertexReverse
            (fun state => state.getD false)
            (.goto fun _ => .innerToken))
          .halt)
  | .moveBoundary =>
      .pop .packed store
        (.branch Option.isSome
          (.push .boundaryReverse
            (fun state => state.getD false)
            (.goto fun _ => .moveBoundary))
          (.goto fun _ => .entryHead))
  | .entryHead =>
      .pop .input store
        (.branch Option.isSome
          (.push .entryReverse
            (fun state => state.getD false)
            (.branch (fun state => state.getD false)
              (.goto fun _ => .moveEntryBoundary)
              (.goto fun _ => .moveEntryVertex)))
          (.goto fun _ => .restoreEntryVertex))
  | .moveEntryVertex =>
      .pop .input store
        (.branch Option.isSome
          (.push .entryReverse
            (fun state => state.getD false)
            (.goto fun _ => .moveEntryVertex))
          (.goto fun _ => .restoreEntryVertex))
  | .moveEntryBoundary =>
      .pop .input store
        (.branch Option.isSome
          (.push .entryReverse
            (fun state => state.getD false)
            (.goto fun _ => .moveEntryBoundary))
          (.goto fun _ => .restoreEntryBoundary))
  | .restoreEntryVertex =>
      .pop .entryReverse store
        (.branch Option.isSome
          (.push .output
            (fun state => state.getD false)
            (.goto fun _ => .restoreEntryVertex))
          (.push .output (fun _ => true)
            (.goto fun _ => .emitVertex)))
  | .restoreEntryBoundary =>
      .pop .entryReverse store
        (.branch Option.isSome
          (.push .output
            (fun state => state.getD false)
            (.goto fun _ => .restoreEntryBoundary))
          (.push .output (fun _ => true)
            (.goto fun _ => .emitBoundary)))
  | .emitVertex =>
      .pop .vertexReverse store
        (.branch Option.isSome
          (.push .output
            (fun state => state.getD false)
            (.push .output (fun _ => false)
              (.goto fun _ => .emitVertex)))
          (.push .output (fun _ => false)
            (.push .output (fun _ => false)
              (.goto fun _ => .dropBoundary))))
  | .emitBoundary =>
      .pop .boundaryReverse store
        (.branch Option.isSome
          (.push .output
            (fun state => state.getD false)
            (.push .output (fun _ => false)
              (.goto fun _ => .emitBoundary)))
          (.push .output (fun _ => false)
            (.push .output (fun _ => false)
              (.goto fun _ => .dropVertex))))
  | .dropVertex =>
      .pop .vertexReverse store
        (.branch Option.isSome
          (.goto fun _ => .dropVertex)
          .halt)
  | .dropBoundary =>
      .pop .boundaryReverse store
        (.branch Option.isSome
          (.goto fun _ => .dropBoundary)
          .halt)

/-- Concrete seven-stack finite TM2. -/
abbrev machine : Turing.FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := .outerToken
  σ := State
  initialState := none
  m := program

/-- Complete stack invariant. -/
def workStacks
    (input packedReverse packed vertexReverse
      boundaryReverse entryReverse output :
      List Bool) :
    ∀ stack : Stack,
      List (machine.Γ stack)
  | .input => input
  | .packedReverse => packedReverse
  | .packed => packed
  | .vertexReverse => vertexReverse
  | .boundaryReverse => boundaryReverse
  | .entryReverse => entryReverse
  | .output => output

/-- Configuration exposing every work word. -/
def cfg
    (label : Label)
    (state : State)
    (input packedReverse packed vertexReverse
      boundaryReverse entryReverse output :
      List Bool) :
    machine.Cfg where
  l := some label
  var := state
  stk :=
    workStacks input packedReverse packed vertexReverse
      boundaryReverse entryReverse output

/-- The standard initial configuration has only the input stack occupied. -/
theorem initList_eq_cfg
    (word : List Bool) :
    Turing.initList machine word =
      cfg .outerToken none
        word [] [] [] [] [] [] := by
  unfold Turing.initList cfg workStacks machine
  congr 1
  funext stack
  cases stack <;> rfl

end Undec.Core.Holant.Complexity.TM2BinaryAttachmentShift
