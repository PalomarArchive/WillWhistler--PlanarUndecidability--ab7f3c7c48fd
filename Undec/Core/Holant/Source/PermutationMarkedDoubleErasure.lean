module

public import Undec.Core.Holant.Source.PermutationMarkedSegmentSwap

/-!
# One target swap followed by two marked erasures

The face-output swap of a physical corner join updates an exact
first-return presentation on a marked set. Erasing its two consumed
targets then gives the first-return presentation on the remaining
set, with the corresponding two `eraseReturnPoint` operations.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

open Equiv Equiv.Perm

theorem FirstReturnOnMarked.swap_erase_two
    {α : Type*} [DecidableEq α]
    (permutation next : Equiv.Perm α)
    (marked : Set α) (first second : α)
    (hfirst : first ∈ marked)
    (hsecond : second ∈ marked)
    (hdistinct : first ≠ second)
    (hreturn : FirstReturnOnMarked permutation marked next) :
    FirstReturnOnMarked
      (Equiv.swap first second * permutation)
      ((marked \ {second}) \ {first})
      (eraseReturnPoint
        (eraseReturnPoint (Equiv.swap first second * next) second) first) := by
  have hswap := hreturn.swap permutation marked next first second
    hfirst hsecond
  have hfirstErased := hswap.erase
    (Equiv.swap first second * permutation) marked
    (Equiv.swap first second * next) second hsecond
  have hfirstStill : first ∈ marked \ {second} :=
    ⟨hfirst, by simpa using hdistinct⟩
  exact hfirstErased.erase
    (Equiv.swap first second * permutation) (marked \ {second})
    (eraseReturnPoint (Equiv.swap first second * next) second)
    first hfirstStill

theorem FirstReturnOnMarked.swap_erase_two_reverse
    {α : Type*} [DecidableEq α]
    (permutation next : Equiv.Perm α)
    (marked : Set α) (first second : α)
    (hfirst : first ∈ marked)
    (hsecond : second ∈ marked)
    (hdistinct : first ≠ second)
    (hreturn : FirstReturnOnMarked permutation marked next) :
    FirstReturnOnMarked
      (Equiv.swap first second * permutation)
      ((marked \ {first}) \ {second})
      (eraseReturnPoint
        (eraseReturnPoint (Equiv.swap first second * next) first) second) := by
  have hswap := hreturn.swap permutation marked next first second
    hfirst hsecond
  have hfirstErased := hswap.erase
    (Equiv.swap first second * permutation) marked
    (Equiv.swap first second * next) first hfirst
  have hsecondStill : second ∈ marked \ {first} :=
    ⟨hsecond, by simpa using hdistinct.symm⟩
  exact hfirstErased.erase
    (Equiv.swap first second * permutation) (marked \ {first})
    (eraseReturnPoint (Equiv.swap first second * next) first)
    second hsecondStill

end Undec.Core.Holant.Source.Permutation
