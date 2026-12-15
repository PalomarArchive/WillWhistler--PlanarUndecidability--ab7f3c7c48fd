module

public import Undec.Core.Holant.Complexity.TM2.BinarySubtraction

/-!
# Binary one-index compression: finite-machine definition

This module fixes the finite six-stack machine used to canonicalise an old
index after deleting one position.  The shared binary-product parser aligns
the removed-position word with the old-index word.  Its comparison scan
retains the old index while deciding whether the removed position lies
strictly below it.

If not, the retained word is canonicalised unchanged.  If so, it is reversed
onto a private stack, decremented once, and canonicalised.  All private
stacks are exposed by `compressionStacks`; local transitions and complete
runs are kept in later, narrower modules.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryCompressOne

open Turing
open Undec.Core.Holant.Complexity.TM2Run
open Undec.Core.Holant.Complexity.TM2BinaryComparison

/-- Shared binary-product machine in one-index-compression mode. -/
abbrev machine : Turing.FinTM2 :=
  machineFor .compressOne

/-- Complete six-stack invariant for binary one-index compression. -/
def compressionStacks
    (input reverse aligned decrement preserved output :
      List Bool) :
    ∀ stack : Stack, List (machine.Γ stack)
  | .input => input
  | .reverse => reverse
  | .aligned => aligned
  | .difference => decrement
  | .preserved => preserved
  | .output => output

@[simp]
theorem compressionStacks_update_input
    (input replacement reverse aligned decrement preserved output :
      List Bool) :
    Function.update
        (compressionStacks input reverse aligned decrement preserved output)
        .input replacement =
      compressionStacks replacement reverse aligned decrement preserved output := by
  funext stack
  cases stack <;> simp [compressionStacks]

@[simp]
theorem compressionStacks_update_reverse
    (input reverse replacement aligned decrement preserved output :
      List Bool) :
    Function.update
        (compressionStacks input reverse aligned decrement preserved output)
        .reverse replacement =
      compressionStacks input replacement aligned decrement preserved output := by
  funext stack
  cases stack <;> simp [compressionStacks]

@[simp]
theorem compressionStacks_update_aligned
    (input reverse aligned replacement decrement preserved output :
      List Bool) :
    Function.update
        (compressionStacks input reverse aligned decrement preserved output)
        .aligned replacement =
      compressionStacks input reverse replacement decrement preserved output := by
  funext stack
  cases stack <;> simp [compressionStacks]

@[simp]
theorem compressionStacks_update_decrement
    (input reverse aligned decrement replacement preserved output :
      List Bool) :
    Function.update
        (compressionStacks input reverse aligned decrement preserved output)
        .difference replacement =
      compressionStacks input reverse aligned replacement preserved output := by
  funext stack
  cases stack <;> simp [compressionStacks]

@[simp]
theorem compressionStacks_update_preserved
    (input reverse aligned decrement preserved replacement output :
      List Bool) :
    Function.update
        (compressionStacks input reverse aligned decrement preserved output)
        .preserved replacement =
      compressionStacks input reverse aligned decrement replacement output := by
  funext stack
  cases stack <;> simp [compressionStacks]

@[simp]
theorem compressionStacks_update_output
    (input reverse aligned decrement preserved output replacement :
      List Bool) :
    Function.update
        (compressionStacks input reverse aligned decrement preserved output)
        .output replacement =
      compressionStacks input reverse aligned decrement preserved replacement := by
  funext stack
  cases stack <;> simp [compressionStacks]

/-- A compression configuration exposing every public and private stack. -/
def cfg
    (label : Label)
    (state : State)
    (input reverse aligned decrement preserved output :
      List Bool) :
    machine.Cfg where
  l := some label
  var := state
  stk :=
    compressionStacks input reverse aligned decrement preserved output

/-- Standard initial configuration of the compression machine. -/
theorem initList_eq_cfg
    (word : List Bool) :
    Turing.initList machine word =
      cfg .firstToken (columnState false)
        word [] [] [] [] [] := by
  unfold Turing.initList cfg compressionStacks
    machine machineFor Operation.initialBorrow
  congr 1
  funext stack
  cases stack <;> rfl

end Undec.Core.Holant.Complexity.TM2BinaryCompressOne
