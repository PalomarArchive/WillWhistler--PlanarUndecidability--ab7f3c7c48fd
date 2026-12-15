module

public import Undec.Core.Holant.Source.GeneratedComponentInvariant
public import Undec.Core.Holant.Source.TwoDartVertexSuppression

/-!
# Component trace for suppressing one displayed two-dart vertex

The survivor system is compared with the old carrier through four named
transposition stages:

1. transpose the two displayed darts in the pairing;
2. isolate the first displayed dart from that pairing;
3. isolate the second displayed dart from that pairing;
4. isolate the first dart from rotation (which also isolates the second
   because rotation displays their literal two-cycle).

The last stage is exactly the fixed extension of
`suppressTwoDartVertex`.  Keeping the stages named makes the component
argument inspectable without expanding a list-valued trace.

This file establishes the structural identities and endpoint connectivity
facts.  It contains no component-count arithmetic and no Euler theorem.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

namespace Permutation

variable {α : Type*}

/-- Membership of a point in one displayed unordered pair. -/
def InDisplayedPair
    (first second point : α) : Prop :=
  point = first ∨ point = second

/-- A literal two-cycle preserves membership in its displayed pair. -/
theorem inDisplayedPair_apply_iff_of_twoCycle
    (permutation : Equiv.Perm α)
    (first second : α)
    (hcycle :
      IsDisplayedTwoCycle
        permutation first second)
    (point : α) :
    InDisplayedPair first second
        (permutation point) ↔
      InDisplayedPair first second point := by
  constructor
  · rintro (hfirst | hsecond)
    · right
      apply permutation.injective
      rw [hfirst, hcycle.second_to_first]
    · left
      apply permutation.injective
      rw [hsecond, hcycle.first_to_second]
  · rintro (rfl | rfl)
    · exact Or.inr hcycle.first_to_second
    · exact Or.inl hcycle.second_to_first

/-- A permutation fixing both displayed points preserves membership in
their pair. -/
theorem inDisplayedPair_apply_iff_of_fixed
    (permutation : Equiv.Perm α)
    (first second : α)
    (hfirst :
      permutation first = first)
    (hsecond :
      permutation second = second)
    (point : α) :
    InDisplayedPair first second
        (permutation point) ↔
      InDisplayedPair first second point := by
  constructor
  · rintro (himage | himage)
    · left
      apply permutation.injective
      rw [himage, hfirst]
    · right
      apply permutation.injective
      rw [himage, hsecond]
  · rintro (rfl | rfl)
    · exact Or.inl hfirst
    · exact Or.inr hsecond

end Permutation

namespace PermutationSystem

open Permutation

variable {α : Type*}

/-- Stage 1: transpose the two displayed pairing darts. -/
def suppressionPairingTwist
    [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α) :
    PermutationSystem α :=
  system.swapRight first second

/-- Stage 2: isolate `first` from the transposed pairing. -/
def suppressionFirstPairingIsolation
    [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α) :
    PermutationSystem α :=
  let twisted :=
    suppressionPairingTwist
      system first second
  twisted.swapRight first (twisted.right first)

/-- Stage 3: isolate `second` from the already first-isolated pairing. -/
def suppressionPairingIsolation
    [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α) :
    PermutationSystem α :=
  let firstIsolated :=
    suppressionFirstPairingIsolation
      system first second
  firstIsolated.swapRight
    second (firstIsolated.right second)

/-- Stage 4: isolate `first` from rotation.  Under the displayed
two-cycle hypothesis this isolates both rotation darts. -/
def suppressionFullIsolation
    [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α) :
    PermutationSystem α :=
  let pairingIsolated :=
    suppressionPairingIsolation
      system first second
  pairingIsolated.swapLeft
    first (pairingIsolated.left first)

@[simp]
theorem suppressionPairingTwist_left
    [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α) :
    (suppressionPairingTwist
      system first second).left =
        system.left :=
  rfl

@[simp]
theorem suppressionPairingTwist_right
    [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α) :
    (suppressionPairingTwist
      system first second).right =
        Equiv.swap first second *
          system.right :=
  rfl

@[simp]
theorem suppressionFirstPairingIsolation_left
    [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α) :
    (suppressionFirstPairingIsolation
      system first second).left =
        system.left :=
  rfl

@[simp]
theorem suppressionFirstPairingIsolation_right
    [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α) :
    (suppressionFirstPairingIsolation
      system first second).right =
        isolatePoint
          (Equiv.swap first second *
            system.right)
          first :=
  rfl

@[simp]
theorem suppressionPairingIsolation_left
    [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α) :
    (suppressionPairingIsolation
      system first second).left =
        system.left :=
  rfl

@[simp]
theorem suppressionPairingIsolation_right
    [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α) :
    (suppressionPairingIsolation
      system first second).right =
        isolatePair
          (Equiv.swap first second *
            system.right)
          first second :=
  rfl

@[simp]
theorem suppressionFullIsolation_left
    [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α) :
    (suppressionFullIsolation
      system first second).left =
        isolatePoint system.left first :=
  rfl

@[simp]
theorem suppressionFullIsolation_right
    [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α) :
    (suppressionFullIsolation
      system first second).right =
        isolatePair
          (Equiv.swap first second *
            system.right)
          first second :=
  rfl

/-- Isolating the first point of a displayed two-cycle fixes the second
point as well. -/
theorem isolatePoint_second_fixed_of_twoCycle
    [DecidableEq α]
    (permutation : Equiv.Perm α)
    (first second : α)
    (hcycle :
      IsDisplayedTwoCycle
        permutation first second) :
    isolatePoint permutation first second =
      second := by
  simp [isolatePoint, Equiv.Perm.mul_apply,
    hcycle.first_to_second,
    hcycle.second_to_first]

/-- The end of the four-stage trace is literally the fixed old-carrier
extension of the suppressed survivor system. -/
theorem suppressionFullIsolation_eq_extendPairFixed
    [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α)
    (hcycle :
      IsDisplayedTwoCycle
        system.left first second) :
    suppressionFullIsolation
        system first second =
      extendPairFixed first second
        (suppressTwoDartVertex
          system first second
          hcycle.distinct) := by
  apply PermutationSystem.ext
  · rw [suppressionFullIsolation_left,
      extendPairFixed_suppressTwoDartVertex_left]
    unfold isolatePair
    exact
      (isolatePoint_eq_of_fixed
        (isolatePoint system.left first)
        second
        (isolatePoint_second_fixed_of_twoCycle
          system.left first second hcycle)).symm
  · rw [suppressionFullIsolation_right,
      extendPairFixed_suppressTwoDartVertex_right]

/-! ## Connectivity at the four trace stages -/

/-- The two displayed darts are connected by their literal rotation
step. -/
theorem connected_first_second_of_displayedTwoCycle
    [Finite α]
    (system : PermutationSystem α)
    (first second : α)
    (hcycle :
      IsDisplayedTwoCycle
        system.left first second) :
    system.Connected first second :=
  Relation.EqvGen.rel _ _
    (Or.inl hcycle.first_to_second)

/-- Transposing the pairing leaves the displayed rotation connection
available. -/
theorem suppressionPairingTwist_connected_first_second
    [Finite α] [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α)
    (hcycle :
      IsDisplayedTwoCycle
        system.left first second) :
    (suppressionPairingTwist
      system first second).Connected
        first second :=
  Relation.EqvGen.rel _ _
    (Or.inl hcycle.first_to_second)

/-- Before the second stage, `first` is connected to its current pairing
image by one pairing step. -/
theorem suppressionPairingTwist_connected_first_right
    [Finite α] [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α) :
    (suppressionPairingTwist
      system first second).Connected
        first
        ((suppressionPairingTwist
          system first second).right first) :=
  Relation.EqvGen.rel _ _
    (Or.inr rfl)

/-- In the open branch, the transposed pairing still sends `first` to its
old far partner. -/
theorem suppressionPairingTwist_right_first_of_open
    [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α)
    (hfixedPointFree :
      ∀ point, system.right point ≠ point)
    (hopen :
      system.right first ≠ second) :
    (suppressionPairingTwist
      system first second).right first =
        system.right first := by
  simp [suppressionPairingTwist,
    Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne
      (hfixedPointFree first) hopen]

/-- The old far partner of `first` maps to `second` in the transposed
pairing. -/
theorem suppressionPairingTwist_right_farPartner
    [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α)
    (hinvolutive :
      Function.Involutive system.right) :
    (suppressionPairingTwist
      system first second).right
        (system.right first) =
      second := by
  simp [suppressionPairingTwist,
    Equiv.Perm.mul_apply,
    hinvolutive first]

/-- After isolating `first`, its old far partner maps to `second`.
Rotation therefore keeps `first` connected to that partner. -/
theorem suppressionFirstPairingIsolation_right_farPartner
    [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α)
    (hdistinct : first ≠ second)
    (hinvolutive :
      Function.Involutive system.right)
    (hfixedPointFree :
      ∀ point, system.right point ≠ point) :
    (suppressionFirstPairingIsolation
      system first second).right
        (system.right first) =
      second := by
  rw [suppressionFirstPairingIsolation_right,
    isolatePoint_apply_of_ne
      (Equiv.swap first second *
        system.right)
      first (system.right first)
      (hfixedPointFree first)]
  have htwistedFar :
      (Equiv.swap first second *
        system.right) (system.right first) =
          second := by
    simpa [Equiv.Perm.mul_apply] using
      suppressionPairingTwist_right_farPartner
        system first second hinvolutive
  rw [htwistedFar, ite_eq_right hdistinct.symm]

/-- The second-stage isolation never changes the component count because
its two swap endpoints remain connected after the swap. -/
theorem suppressionFirstPairingIsolation_connected_first_twistedPartner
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
      system first second).Connected
        first
        ((suppressionPairingTwist
          system first second).right first) := by
  by_cases hclosed :
      system.right first = second
  · have htwistedFixed :
        (suppressionPairingTwist
          system first second).right first =
            first := by
      simp [suppressionPairingTwist,
        Equiv.Perm.mul_apply, hclosed]
    rw [htwistedFixed]
    exact Relation.EqvGen.refl first
  · rw [
      suppressionPairingTwist_right_first_of_open
        system first second hfixedPointFree
        hclosed]
    have hfirstSecond :
        (suppressionFirstPairingIsolation
          system first second).Connected
            first second :=
      Relation.EqvGen.rel _ _
        (Or.inl hcycle.first_to_second)
    have hpartnerSecond :
        (suppressionFirstPairingIsolation
          system first second).Connected
            (system.right first) second :=
      Relation.EqvGen.rel _ _
        (Or.inr
          (suppressionFirstPairingIsolation_right_farPartner
            system first second hcycle.distinct
            hinvolutive hfixedPointFree))
    exact
      Relation.EqvGen.trans _ second _
        hfirstSecond
        (Relation.EqvGen.symm _ _
          hpartnerSecond)

/-- In the open branch, transposition leaves the second dart paired to its
old far partner. -/
theorem suppressionPairingTwist_right_second_of_open
    [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α)
    (hinvolutive :
      Function.Involutive system.right)
    (hfixedPointFree :
      ∀ point, system.right point ≠ point)
    (hopen :
      system.right first ≠ second) :
    (suppressionPairingTwist
      system first second).right second =
        system.right second := by
  have hneFirst :
      system.right second ≠ first :=
    IsDisplayedTwoCycle.right_second_ne_first_of_open
      system.right hinvolutive hopen
  simp [suppressionPairingTwist,
    Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne
      hneFirst (hfixedPointFree second)]

/-- In the open branch, isolating `first` still leaves `second` paired to
its old far partner. -/
theorem suppressionFirstPairingIsolation_right_second_of_open
    [DecidableEq α]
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
    (suppressionFirstPairingIsolation
      system first second).right second =
        system.right second := by
  have hneFirst :
      system.right second ≠ first :=
    IsDisplayedTwoCycle.right_second_ne_first_of_open
      system.right hinvolutive hopen
  have htwistedSecond :
      (Equiv.swap first second *
        system.right) second =
          system.right second := by
    exact
      suppressionPairingTwist_right_second_of_open
        system first second
        hinvolutive hfixedPointFree hopen
  rw [suppressionFirstPairingIsolation_right,
    isolatePoint_apply_of_ne
      (Equiv.swap first second *
        system.right)
      first second hcycle.distinct.symm,
    htwistedSecond,
    ite_eq_right hneFirst]

/-- In the closed branch, the transposed pairing fixes `second`. -/
theorem suppressionPairingTwist_right_second_of_closed
    [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α)
    (hinvolutive :
      Function.Involutive system.right)
    (hclosed :
      system.right first = second) :
    (suppressionPairingTwist
      system first second).right second =
        second := by
  have hreverse :
      system.right second = first := by
    rw [← hclosed, hinvolutive]
  simp [suppressionPairingTwist,
    Equiv.Perm.mul_apply, hreverse]

/-- First-pairing isolation leaves the already fixed second dart fixed in
the closed branch. -/
theorem suppressionFirstPairingIsolation_right_second_of_closed
    [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α)
    (hdistinct : first ≠ second)
    (hinvolutive :
      Function.Involutive system.right)
    (hclosed :
      system.right first = second) :
    (suppressionFirstPairingIsolation
      system first second).right second =
        second := by
  have htwistedSecond :
      (Equiv.swap first second *
        system.right) second =
          second := by
    exact
      suppressionPairingTwist_right_second_of_closed
        system first second hinvolutive hclosed
  rw [suppressionFirstPairingIsolation_right,
    isolatePoint_apply_of_ne
      (Equiv.swap first second *
        system.right)
      first second hdistinct.symm,
    htwistedSecond,
    ite_eq_right hdistinct.symm]

/-- Before the third stage, `second` is connected to its current pairing
image by one pairing step. -/
theorem suppressionFirstPairingIsolation_connected_second_right
    [Finite α] [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α) :
    (suppressionFirstPairingIsolation
      system first second).Connected
        second
        ((suppressionFirstPairingIsolation
          system first second).right second) :=
  Relation.EqvGen.rel _ _
    (Or.inr rfl)

/-- In the closed branch, the third-stage swap has equal endpoints and
therefore remains connected after the swap. -/
theorem suppressionPairingIsolation_connected_second_firstIsolatedPartner_of_closed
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
      system first second).Connected
        second
        ((suppressionFirstPairingIsolation
          system first second).right second) := by
  rw [
    suppressionFirstPairingIsolation_right_second_of_closed
      system first second hcycle.distinct
      hinvolutive hclosed]
  exact Relation.EqvGen.refl second

/-- In the open branch, the third-stage pairing isolation separates the
displayed rotation pair from the second dart's old far partner. -/
theorem suppressionPairingIsolation_not_connected_second_firstIsolatedPartner_of_open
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
    ¬ (suppressionPairingIsolation
        system first second).Connected
          second
          ((suppressionFirstPairingIsolation
            system first second).right second) := by
  have htarget :
      (suppressionFirstPairingIsolation
        system first second).right second =
          system.right second :=
    suppressionFirstPairingIsolation_right_second_of_open
      system first second hcycle
      hinvolutive hfixedPointFree hopen
  have htargetNeFirst :
      (suppressionFirstPairingIsolation
        system first second).right second ≠
          first := by
    rw [htarget]
    exact
      IsDisplayedTwoCycle.right_second_ne_first_of_open
        system.right hinvolutive hopen
  have htargetNeSecond :
      (suppressionFirstPairingIsolation
        system first second).right second ≠
          second := by
    rw [htarget]
    exact hfixedPointFree second
  intro hconnected
  have hmembership :=
    (suppressionPairingIsolation
      system first second).predicate_iff_of_connected
        (InDisplayedPair first second)
        (fun point => by
          rw [suppressionPairingIsolation_left]
          exact
            inDisplayedPair_apply_iff_of_twoCycle
              system.left first second hcycle point)
        (fun point => by
          exact
            inDisplayedPair_apply_iff_of_fixed
              (suppressionPairingIsolation
                system first second).right
              first second
              (by
                rw [suppressionPairingIsolation_right,
                  isolatePair_first
                    (Equiv.swap first second *
                      system.right)
                    first second hcycle.distinct])
              (by
                rw [suppressionPairingIsolation_right,
                  isolatePair_second])
              point)
        hconnected
  rcases hmembership.mp (Or.inr rfl) with
    hfirst | hsecond
  · exact htargetNeFirst hfirst
  · exact htargetNeSecond hsecond

/-- Before rotation isolation, the two displayed darts remain connected by
their unchanged rotation step. -/
theorem suppressionPairingIsolation_connected_first_second
    [Finite α] [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α)
    (hcycle :
      IsDisplayedTwoCycle
        system.left first second) :
    (suppressionPairingIsolation
      system first second).Connected
        first second :=
  Relation.EqvGen.rel _ _
    (Or.inl hcycle.first_to_second)

/-- After the final rotation isolation, the two displayed darts are
distinct singleton components. -/
theorem suppressionFullIsolation_not_connected_first_second
    [Finite α] [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α)
    (hcycle :
      IsDisplayedTwoCycle
        system.left first second) :
    ¬ (suppressionFullIsolation
        system first second).Connected
          first second := by
  apply
    (suppressionFullIsolation
      system first second).not_connected_of_fixed
        hcycle.distinct
  · rw [suppressionFullIsolation_left,
      isolatePoint_selected]
  · rw [suppressionFullIsolation_right,
      isolatePair_first
        (Equiv.swap first second *
          system.right)
        first second hcycle.distinct]

end PermutationSystem

end Undec.Core.Holant.Source
