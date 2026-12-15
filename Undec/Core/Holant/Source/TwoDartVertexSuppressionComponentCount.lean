module

public import Undec.Core.Holant.Source.TwoDartVertexSuppressionComponentTrace

/-!
# Component counts for suppressing one displayed two-dart vertex

This file applies the one-swap component-count theorems to the four named
stages in `TwoDartVertexSuppressionComponentTrace`.

The audit table is:

| stage | closed branch | open branch |
|---|---:|---:|
| transpose pairing | `0` | `0` |
| isolate first pairing dart | `0` | `0` |
| isolate second pairing dart | `0` | `+1` |
| isolate displayed rotation | `+1` | `+1` |

The fixed extension contains two extra singleton components.  Removing
those bookkeeping singletons gives the final survivor equations:

* closed: `suppressed.componentCount + 1 = old.componentCount`;
* open: `suppressed.componentCount = old.componentCount`.

No face-orbit or Euler calculation appears here.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.PermutationSystem

open Permutation

variable {α : Type*}

/-- Stage 1 preserves component count: rotation connects the transposed
pairing endpoints before and after the swap. -/
theorem suppressionPairingTwist_componentCount
    [Fintype α] [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α)
    (hcycle :
      IsDisplayedTwoCycle
        system.left first second) :
    (suppressionPairingTwist
      system first second).componentCount =
        system.componentCount := by
  change
    (system.swapRight
      first second).componentCount =
        system.componentCount
  exact
    system.componentCount_swapRight_eq_of_connected
      (connected_first_second_of_displayedTwoCycle
        system first second hcycle)
      (suppressionPairingTwist_connected_first_second
        system first second hcycle)

/-- Stage 2 preserves component count: after isolating `first` from the
pairing, rotation still connects it to its old far partner. -/
theorem suppressionFirstPairingIsolation_componentCount
    [Fintype α] [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α)
    (hcycle :
      IsDisplayedTwoCycle
        system.left first second)
    (hinvolutive :
      Function.Involutive system.right)
    (hfixedPointFree :
      ∀ point, system.right point ≠ point) :
    (suppressionFirstPairingIsolation
      system first second).componentCount =
        (suppressionPairingTwist
          system first second).componentCount := by
  change
    ((suppressionPairingTwist
      system first second).swapRight
        first
        ((suppressionPairingTwist
          system first second).right first)).componentCount =
      (suppressionPairingTwist
        system first second).componentCount
  exact
    (suppressionPairingTwist
      system first second).componentCount_swapRight_eq_of_connected
        (suppressionPairingTwist_connected_first_right
          system first second)
        (suppressionFirstPairingIsolation_connected_first_twistedPartner
          system first second hcycle
          hinvolutive hfixedPointFree)

/-- In the closed branch, stage 3 has equal endpoints and preserves
component count. -/
theorem suppressionPairingIsolation_componentCount_of_closed
    [Fintype α] [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α)
    (hcycle :
      IsDisplayedTwoCycle
        system.left first second)
    (hinvolutive :
      Function.Involutive system.right)
    (hclosed :
      system.right first = second) :
    (suppressionPairingIsolation
      system first second).componentCount =
        (suppressionFirstPairingIsolation
          system first second).componentCount := by
  change
    ((suppressionFirstPairingIsolation
      system first second).swapRight
        second
        ((suppressionFirstPairingIsolation
          system first second).right second)).componentCount =
      (suppressionFirstPairingIsolation
        system first second).componentCount
  exact
    (suppressionFirstPairingIsolation
      system first second).componentCount_swapRight_eq_of_connected
        (suppressionFirstPairingIsolation_connected_second_right
          system first second)
        (suppressionPairingIsolation_connected_second_firstIsolatedPartner_of_closed
          system first second hcycle
          hinvolutive hclosed)

/-- In the open branch, stage 3 separates the displayed rotation pair from
the survivor component and increases component count by one. -/
theorem suppressionPairingIsolation_componentCount_of_open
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
    (suppressionPairingIsolation
      system first second).componentCount =
        (suppressionFirstPairingIsolation
          system first second).componentCount +
          1 := by
  change
    ((suppressionFirstPairingIsolation
      system first second).swapRight
        second
        ((suppressionFirstPairingIsolation
          system first second).right second)).componentCount =
      (suppressionFirstPairingIsolation
        system first second).componentCount + 1
  exact
    (suppressionFirstPairingIsolation
      system first second).componentCount_swapRight_eq_add_one_of_split
        (suppressionFirstPairingIsolation_connected_second_right
          system first second)
        (suppressionPairingIsolation_not_connected_second_firstIsolatedPartner_of_open
          system first second hcycle
          hinvolutive hfixedPointFree hopen)

/-- Stage 4 always splits the two displayed darts into two bookkeeping
singletons and therefore increases component count by one. -/
theorem suppressionFullIsolation_componentCount
    [Fintype α] [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α)
    (hcycle :
      IsDisplayedTwoCycle
        system.left first second) :
    (suppressionFullIsolation
      system first second).componentCount =
        (suppressionPairingIsolation
          system first second).componentCount +
          1 := by
  have hnew :
      ¬ ((suppressionPairingIsolation
          system first second).swapLeft
            first second).Connected
              first second := by
    simpa [suppressionFullIsolation,
      suppressionPairingIsolation_left,
      hcycle.first_to_second] using
        (suppressionFullIsolation_not_connected_first_second
          system first second hcycle)
  have hcount :=
    (suppressionPairingIsolation
      system first second).componentCount_swapLeft_eq_add_one_of_split
        (suppressionPairingIsolation_connected_first_second
          system first second hcycle)
        hnew
  simpa [suppressionFullIsolation,
    suppressionPairingIsolation_left,
    hcycle.first_to_second] using hcount

/-- On the old carrier, the full four-stage isolation has one more
component than the original system in the closed branch. -/
theorem suppressionFullIsolation_componentCount_of_closed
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
    (suppressionFullIsolation
      system first second).componentCount =
        system.componentCount + 1 := by
  have htwist :=
    suppressionPairingTwist_componentCount
      system first second hcycle
  have hfirst :=
    suppressionFirstPairingIsolation_componentCount
      system first second hcycle
      hinvolutive hfixedPointFree
  have hsecond :=
    suppressionPairingIsolation_componentCount_of_closed
      system first second hcycle
      hinvolutive hclosed
  have hrotation :=
    suppressionFullIsolation_componentCount
      system first second hcycle
  omega

/-- On the old carrier, the full four-stage isolation has two more
components than the original system in the open branch. -/
theorem suppressionFullIsolation_componentCount_of_open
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
    (suppressionFullIsolation
      system first second).componentCount =
        system.componentCount + 2 := by
  have htwist :=
    suppressionPairingTwist_componentCount
      system first second hcycle
  have hfirst :=
    suppressionFirstPairingIsolation_componentCount
      system first second hcycle
      hinvolutive hfixedPointFree
  have hsecond :=
    suppressionPairingIsolation_componentCount_of_open
      system first second hcycle
      hinvolutive hfixedPointFree hopen
  have hrotation :=
    suppressionFullIsolation_componentCount
      system first second hcycle
  omega

/-- Suppressing an isolated displayed two-dart component removes exactly
one generated component. -/
theorem suppressTwoDartVertex_componentCount_add_one_of_closed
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
    (suppressTwoDartVertex
        system first second
        hcycle.distinct).componentCount +
        1 =
      system.componentCount := by
  have hextension :=
    componentCount_extendPairFixed
      first second hcycle.distinct
      (suppressTwoDartVertex
        system first second
        hcycle.distinct)
  have hfull :=
    suppressionFullIsolation_componentCount_of_closed
      system first second hcycle
      hinvolutive hfixedPointFree hclosed
  rw [suppressionFullIsolation_eq_extendPairFixed
    system first second hcycle] at hfull
  omega

/-- Suppressing an open displayed two-dart vertex preserves generated
component count. -/
theorem suppressTwoDartVertex_componentCount_of_open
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
    (suppressTwoDartVertex
      system first second
      hcycle.distinct).componentCount =
        system.componentCount := by
  have hextension :=
    componentCount_extendPairFixed
      first second hcycle.distinct
      (suppressTwoDartVertex
        system first second
        hcycle.distinct)
  have hfull :=
    suppressionFullIsolation_componentCount_of_open
      system first second hcycle
      hinvolutive hfixedPointFree hopen
  rw [suppressionFullIsolation_eq_extendPairFixed
    system first second hcycle] at hfull
  omega

end Undec.Core.Holant.Source.PermutationSystem
