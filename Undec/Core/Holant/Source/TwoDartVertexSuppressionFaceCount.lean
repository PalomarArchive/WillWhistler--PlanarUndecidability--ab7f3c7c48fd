module

public import Undec.Core.Holant.Source.TwoDartVertexSuppression

/-!
# Face counts for suppressing one displayed two-dart vertex

This file audits only the face-orbit part of two-dart suppression.  The
structural identity proved in `TwoDartVertexSuppression` says that the new
face permutation is obtained by deleting the two displayed darts from the
old face permutation.  There are exactly two cases:

* `right first = second`: the displayed vertex and edge form an isolated
  spherical component, and deletion removes two singleton face orbits;
* `right first ≠ second`: both deleted face darts lie on non-singleton
  face orbits, and deletion preserves the face-orbit count.

No generated-component or Euler calculation appears here.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

namespace Permutation

variable {α : Type*}

/-- Deleting one fixed point leaves a distinct fixed point fixed. -/
theorem erasePoint_second_fixed_of_fixed
    [DecidableEq α]
    (permutation : Equiv.Perm α)
    (first second : α)
    (hdistinct : first ≠ second)
    (hsecond :
      permutation second = second) :
    erasePoint permutation first
        (secondAfterFirst hdistinct) =
      secondAfterFirst hdistinct := by
  apply Subtype.ext
  rw [erasePoint_apply_val]
  change
    (if permutation second = first
      then permutation first
      else permutation second) =
        second
  rw [hsecond, ite_eq_right hdistinct.symm]

end Permutation

namespace PermutationSystem

open Permutation

variable {α : Type*}

/-- Suppressing an isolated displayed two-dart component removes exactly
two face orbits. -/
theorem suppressTwoDartVertex_faceOrbitCount_add_two_of_closed
    [Fintype α] [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α)
    (hcycle :
      IsDisplayedTwoCycle
        system.left first second)
    (hinvolutive :
      Function.Involutive system.right)
    (hfixedPointFree :
      ∀ point, system.right point ≠ point)
    (hclosed :
      system.right first = second) :
    orbitCount
          ((suppressTwoDartVertex
              system first second
              hcycle.distinct).left *
            (suppressTwoDartVertex
              system first second
              hcycle.distinct).right) +
        2 =
      orbitCount
        (system.left * system.right) := by
  rw [suppressTwoDartVertex_mul_eq_erasePair
    system first second hcycle
    hinvolutive hfixedPointFree]
  have hfirst :
      (system.left * system.right) first =
        first :=
    hcycle.mul_right_first_fixed_of_closed
      system.right hclosed
  have hsecond :
      (system.left * system.right) second =
        second :=
    hcycle.mul_right_second_fixed_of_closed
      system.right hinvolutive hclosed
  have hsecondAfter :
      erasePoint
          (system.left * system.right) first
          (secondAfterFirst hcycle.distinct) =
        secondAfterFirst hcycle.distinct :=
    erasePoint_second_fixed_of_fixed
      (system.left * system.right)
      first second hcycle.distinct hsecond
  have hcount :=
    orbitCount_erasePair_add_losses
      (system.left * system.right)
      first second hcycle.distinct
  unfold erasedOrbitLoss at hcount
  rw [ite_eq_left hsecondAfter,
    ite_eq_left hfirst] at hcount
  omega

/-- Suppressing an open displayed two-dart vertex preserves the number of
face orbits. -/
theorem suppressTwoDartVertex_faceOrbitCount_of_open
    [Fintype α] [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α)
    (hcycle :
      IsDisplayedTwoCycle
        system.left first second)
    (hinvolutive :
      Function.Involutive system.right)
    (hfixedPointFree :
      ∀ point, system.right point ≠ point)
    (hopen :
      system.right first ≠ second) :
    orbitCount
          ((suppressTwoDartVertex
              system first second
              hcycle.distinct).left *
            (suppressTwoDartVertex
              system first second
              hcycle.distinct).right) =
      orbitCount
        (system.left * system.right) := by
  rw [suppressTwoDartVertex_mul_eq_erasePair
    system first second hcycle
    hinvolutive hfixedPointFree]
  have hfirst :
      (system.left * system.right) first ≠
        first :=
    hcycle.mul_right_first_moved_of_open
      system.right hopen
  have hsecondAfter :
      erasePoint
          (system.left * system.right) first
          (secondAfterFirst hcycle.distinct) ≠
        secondAfterFirst hcycle.distinct :=
    hcycle.erasePoint_mul_right_second_moved_of_open
      system.right hinvolutive
      hfixedPointFree hopen
  have hcount :=
    orbitCount_erasePair_add_losses
      (system.left * system.right)
      first second hcycle.distinct
  unfold erasedOrbitLoss at hcount
  rw [ite_eq_right hsecondAfter,
    ite_eq_right hfirst] at hcount
  omega

end PermutationSystem

end Undec.Core.Holant.Source
