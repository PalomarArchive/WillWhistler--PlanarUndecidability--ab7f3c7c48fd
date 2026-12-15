module

public import Undec.Core.Holant.Source.GeneratedComponentEulerSurgery
public import Undec.Core.Holant.Source.Substitution.GeneratedComponentExtension
public import Undec.Core.Holant.Source.Substitution.MapSplice

/-!
# Suppressing a displayed two-dart vertex

After the orientation-compatible interface cut, every matched interface
pair is a displayed two-dart rotation cycle.  Substitution then removes
those two darts and splices their edge partners.  This module isolates that
operation on a neutral two-permutation system.

The proof is developed in visibly separate layers:

* a proof object records the exact two-cycle equations;
* `suppressTwoDartVertex` gives the survivor system;
* fixed-extension identities expose the operation back on the old carrier;
* rotation-orbit loss is proved independently of the component and face
  arguments.

The eventual Euler-preservation theorem is deliberately downstream of
these declarations.  There is no shape code, boundary order, substitution,
surface, planarity, or colouring declaration here.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

namespace Permutation

variable {α : Type*}

/-- Two distinct displayed points form one literal two-cycle. -/
structure IsDisplayedTwoCycle
    (permutation : Equiv.Perm α)
    (first second : α) : Prop where
  distinct : first ≠ second
  first_to_second :
    permutation first = second
  second_to_first :
    permutation second = first

namespace IsDisplayedTwoCycle

variable {permutation : Equiv.Perm α}
variable {first second : α}

/-- The first point of a displayed two-cycle is moved. -/
theorem first_moved
    (hcycle :
      IsDisplayedTwoCycle
        permutation first second) :
    permutation first ≠ first := by
  rw [hcycle.first_to_second]
  exact hcycle.distinct.symm

/-- The second point becomes fixed after bypassing the first point of a
displayed two-cycle. -/
theorem erasePoint_second_fixed
    [DecidableEq α]
    (hcycle :
      IsDisplayedTwoCycle
        permutation first second) :
    erasePoint permutation first
        (secondAfterFirst hcycle.distinct) =
      secondAfterFirst hcycle.distinct := by
  apply Subtype.ext
  rw [erasePoint_apply_val]
  change
    (if permutation second = first
      then permutation first
      else permutation second) =
        second
  rw [ite_eq_left hcycle.second_to_first,
    hcycle.first_to_second]

/-- Deleting a displayed two-cycle removes exactly one permutation orbit. -/
theorem orbitCount_erasePair_add_one
    [Fintype α] [DecidableEq α]
    (hcycle :
      IsDisplayedTwoCycle
        permutation first second) :
    orbitCount
        (erasePair permutation
          first second hcycle.distinct) +
        1 =
      orbitCount permutation := by
  have hcount :=
    orbitCount_erasePair_add_losses
      permutation first second
      hcycle.distinct
  unfold erasedOrbitLoss at hcount
  rw [
    ite_eq_right hcycle.first_moved,
    ite_eq_left hcycle.erasePoint_second_fixed
  ] at hcount
  omega

/-- If the pairing closes the displayed two-cycle into an isolated edge,
the first face dart is fixed. -/
theorem mul_right_first_fixed_of_closed
    (hcycle :
      IsDisplayedTwoCycle
        permutation first second)
    (right : Equiv.Perm α)
    (hclosed :
      right first = second) :
    (permutation * right) first =
      first := by
  simp [Equiv.Perm.mul_apply,
    hclosed, hcycle.second_to_first]

/-- Involutivity makes the second face dart fixed in the same closed-edge
branch. -/
theorem mul_right_second_fixed_of_closed
    (hcycle :
      IsDisplayedTwoCycle
        permutation first second)
    (right : Equiv.Perm α)
    (hinvolutive :
      Function.Involutive right)
    (hclosed :
      right first = second) :
    (permutation * right) second =
      second := by
  have hreverse :
      right second = first := by
    rw [← hclosed,
      hinvolutive]
  simp [Equiv.Perm.mul_apply,
    hreverse, hcycle.first_to_second]

/-- In the open branch, the first old face dart is moved. -/
theorem mul_right_first_moved_of_open
    (hcycle :
      IsDisplayedTwoCycle
        permutation first second)
    (right : Equiv.Perm α)
    (hopen :
      right first ≠ second) :
    (permutation * right) first ≠
      first := by
  intro hfixed
  apply hopen
  apply permutation.injective
  change
    permutation (right first) =
      first at hfixed
  rw [hfixed,
    hcycle.second_to_first]

/-- In the open branch, involutivity excludes the reverse closed pairing. -/
theorem right_second_ne_first_of_open
    (right : Equiv.Perm α)
    (hinvolutive :
      Function.Involutive right)
    (hopen :
      right first ≠ second) :
    right second ≠ first := by
  intro hreverse
  apply hopen
  have himage :=
    congrArg right hreverse
  rw [hinvolutive] at himage
  exact himage.symm

/-- In the open branch, the second old face dart is moved as well. -/
theorem mul_right_second_moved_of_open
    (hcycle :
      IsDisplayedTwoCycle
        permutation first second)
    (right : Equiv.Perm α)
    (hinvolutive :
      Function.Involutive right)
    (hopen :
      right first ≠ second) :
    (permutation * right) second ≠
      second := by
  intro hfixed
  have hreverse :
      right second = first := by
    apply permutation.injective
    change
      permutation (right second) =
        second at hfixed
    rw [hfixed,
      hcycle.first_to_second]
  exact
    right_second_ne_first_of_open
      right hinvolutive hopen hreverse

/-- In the open branch, the first face step does not land at the second
deleted dart. -/
theorem mul_right_first_ne_second_of_open
    (hcycle :
      IsDisplayedTwoCycle
        permutation first second)
    (right : Equiv.Perm α)
    (hfixedPointFree :
      ∀ point, right point ≠ point) :
    (permutation * right) first ≠
      second := by
  intro hequal
  have hfixed :
      right first = first := by
    apply permutation.injective
    change
      permutation (right first) =
        second at hequal
    rw [hequal,
      hcycle.first_to_second]
  exact hfixedPointFree first hfixed

/-- After deleting the first face dart, the second is still moved in the
open branch. -/
theorem erasePoint_mul_right_second_moved_of_open
    [DecidableEq α]
    (hcycle :
      IsDisplayedTwoCycle
        permutation first second)
    (right : Equiv.Perm α)
    (hinvolutive :
      Function.Involutive right)
    (hfixedPointFree :
      ∀ point, right point ≠ point)
    (hopen :
      right first ≠ second) :
    erasePoint
        (permutation * right) first
        (secondAfterFirst
          hcycle.distinct) ≠
      secondAfterFirst hcycle.distinct := by
  intro hequal
  have hvalue :=
    congrArg Subtype.val hequal
  rw [erasePoint_apply_val] at hvalue
  change
    (if (permutation * right) second = first
      then (permutation * right) first
      else (permutation * right) second) =
        second at hvalue
  by_cases hlandsFirst :
      (permutation * right) second =
        first
  · rw [ite_eq_left hlandsFirst] at hvalue
    exact
      hcycle.mul_right_first_ne_second_of_open
        right hfixedPointFree hvalue
  · rw [ite_eq_right hlandsFirst] at hvalue
    exact
      hcycle.mul_right_second_moved_of_open
        right hinvolutive hopen hvalue

end IsDisplayedTwoCycle

/-- If a survivor was paired to the first deleted dart, deleting the
two-cycle from the old face permutation bypasses to the second dart's far
partner. -/
theorem erasePair_mul_apply_of_right_eq_first
    [DecidableEq α]
    (left right : Equiv.Perm α)
    (first second : α)
    (hcycle :
      IsDisplayedTwoCycle left first second)
    (hfixedPointFree :
      ∀ point, right point ≠ point)
    (survivor : PairSurvivor first second)
    (hpairedFirst :
      right survivor.val = first) :
    (erasePair
        (left * right)
        first second hcycle.distinct
        survivor).val =
      left (right second) := by
  rw [erasePair_apply_val]
  have hfaceCandidate :
      (left * right) survivor.val =
        second := by
    simp [Equiv.Perm.mul_apply,
      hpairedFirst,
      hcycle.first_to_second]
  have hcandidateFirstStage :
      erasePoint
          (left * right)
          first
          (pairSurvivorAfterFirst survivor) =
        ⟨second, hcycle.distinct.symm⟩ := by
    apply Subtype.ext
    rw [erasePoint_apply_val]
    change
      (if
          (left * right) survivor.val =
            first
        then
          (left * right) first
        else
          (left * right) survivor.val) =
        second
    rw [ite_eq_right (by
      rw [hfaceCandidate]
      exact hcycle.distinct.symm),
      hfaceCandidate]
  rw [hcandidateFirstStage]
  have hsecondFirstStage :
      erasePoint
          (left * right)
          first
          (secondAfterFirst
            hcycle.distinct) =
        ⟨left (right second), by
          intro hequal
          have hrightSecond :
              right second = second := by
            apply left.injective
            rw [hequal,
              hcycle.second_to_first]
          exact
            hfixedPointFree second
              hrightSecond⟩ := by
    apply Subtype.ext
    rw [erasePoint_apply_val]
    change
      (if
          left (right second) =
            first
        then
          left (right first)
        else
          left (right second)) =
        left (right second)
    rw [ite_eq_right (by
      intro hequal
      have hrightSecond :
          right second = second := by
        apply left.injective
        rw [hequal,
          hcycle.second_to_first]
      exact
        hfixedPointFree second
          hrightSecond)]
  have hequal :
      (⟨second, hcycle.distinct.symm⟩ :
        {candidate : α // candidate ≠ first}) =
        secondAfterFirst hcycle.distinct :=
    Subtype.ext rfl
  rw [ite_eq_left hequal,
    hsecondFirstStage]

/-- Symmetric bypass formula when a survivor was paired to the second
deleted dart. -/
theorem erasePair_mul_apply_of_right_eq_second
    [DecidableEq α]
    (left right : Equiv.Perm α)
    (first second : α)
    (hcycle :
      IsDisplayedTwoCycle left first second)
    (hfixedPointFree :
      ∀ point, right point ≠ point)
    (survivor : PairSurvivor first second)
    (hpairedSecond :
      right survivor.val = second) :
    (erasePair
        (left * right)
        first second hcycle.distinct
        survivor).val =
      left (right first) := by
  rw [erasePair_apply_val]
  have hfaceCandidate :
      (left * right) survivor.val =
        first := by
    simp [Equiv.Perm.mul_apply,
      hpairedSecond,
      hcycle.second_to_first]
  have hrightFirstNeSecond :
      right first ≠ second := by
    intro hequal
    have hsurvivorFirst :
        survivor.val = first := by
      apply right.injective
      rw [hpairedSecond, hequal]
    exact survivor.prop.1 hsurvivorFirst
  have hfaceFirstNeFirst :
      left (right first) ≠ first := by
    intro hequal
    have hrightFirst :
        right first = second := by
      apply left.injective
      rw [hequal,
        hcycle.second_to_first]
    exact hrightFirstNeSecond
      hrightFirst
  have hfaceFirstNeSecond :
      left (right first) ≠ second := by
    intro hequal
    have hrightFirst :
        right first = first := by
      apply left.injective
      rw [hequal,
        hcycle.first_to_second]
    exact hfixedPointFree first
      hrightFirst
  have hcandidateFirstStage :
      erasePoint
          (left * right)
          first
          (pairSurvivorAfterFirst survivor) =
        ⟨left (right first),
          hfaceFirstNeFirst⟩ := by
    apply Subtype.ext
    rw [erasePoint_apply_val]
    change
      (if
          (left * right) survivor.val =
            first
        then
          left (right first)
        else
          (left * right) survivor.val) =
        left (right first)
    rw [ite_eq_left hfaceCandidate]
  rw [hcandidateFirstStage]
  have hnotSecond :
      (⟨left (right first),
        hfaceFirstNeFirst⟩ :
          {candidate : α // candidate ≠ first}) ≠
        secondAfterFirst hcycle.distinct := by
    intro hequal
    exact hfaceFirstNeSecond
      (congrArg Subtype.val hequal)
  rw [ite_eq_right hnotSecond]

/-- Away from both pairing endpoints, deleting the two-cycle leaves the
old face step unchanged. -/
theorem erasePair_mul_apply_of_right_ne
    [DecidableEq α]
    (left right : Equiv.Perm α)
    (first second : α)
    (hcycle :
      IsDisplayedTwoCycle left first second)
    (survivor : PairSurvivor first second)
    (hnotFirst :
      right survivor.val ≠ first)
    (hnotSecond :
      right survivor.val ≠ second) :
    (erasePair
        (left * right)
        first second hcycle.distinct
        survivor).val =
      left (right survivor.val) := by
  have hfaceNotFirst :
      (left * right) survivor.val ≠
        first := by
    intro hequal
    change
      left (right survivor.val) =
        first at hequal
    apply hnotSecond
    apply left.injective
    rw [hequal,
      hcycle.second_to_first]
  have hfaceNotSecond :
      (left * right) survivor.val ≠
        second := by
    intro hequal
    change
      left (right survivor.val) =
        second at hequal
    apply hnotFirst
    apply left.injective
    rw [hequal,
      hcycle.first_to_second]
  have herase :=
    erasePair_apply_of_image_ne
      (left * right)
      first second hcycle.distinct
      survivor hfaceNotFirst
      hfaceNotSecond
  exact congrArg Subtype.val herase

/-- **Two-dart face identity.**  Erasing the two-cycle from rotation and
splicing the pairing has exactly the same survivor face permutation as
erasing the two darts directly from the old face permutation. -/
theorem erasePair_mul_splicePairing
    [DecidableEq α]
    (left right : Equiv.Perm α)
    (first second : α)
    (hcycle :
      IsDisplayedTwoCycle left first second)
    (hinvolutive :
      Function.Involutive right)
    (hfixedPointFree :
      ∀ point, right point ≠ point) :
    erasePair left
          first second hcycle.distinct *
        splicePairing right
          first second hcycle.distinct =
      erasePair
        (left * right)
        first second hcycle.distinct := by
  apply Equiv.ext
  intro survivor
  apply Subtype.ext
  rw [Equiv.Perm.mul_apply]
  have hleftFirst :
      left
          ((splicePairing right
            first second hcycle.distinct
            survivor).val) ≠
        first := by
    intro hequal
    have hvalue :
        (splicePairing right
          first second hcycle.distinct
          survivor).val =
            second := by
      apply left.injective
      rw [hequal, hcycle.second_to_first]
    exact
      (splicePairing right
        first second hcycle.distinct
        survivor).prop.2 hvalue
  have hleftSecond :
      left
          ((splicePairing right
            first second hcycle.distinct
            survivor).val) ≠
        second := by
    intro hequal
    have hvalue :
        (splicePairing right
          first second hcycle.distinct
          survivor).val =
            first := by
      apply left.injective
      rw [hequal, hcycle.first_to_second]
    exact
      (splicePairing right
        first second hcycle.distinct
        survivor).prop.1 hvalue
  have heraseLeft :=
    erasePair_apply_of_image_ne
      left first second hcycle.distinct
      (splicePairing right
        first second hcycle.distinct survivor)
      hleftFirst hleftSecond
  calc
    (erasePair left first second
        hcycle.distinct
        (splicePairing right first second
          hcycle.distinct survivor)).val =
        left
          ((splicePairing right
            first second hcycle.distinct
            survivor).val) :=
      congrArg Subtype.val heraseLeft
    _ =
        (erasePair (left * right)
          first second hcycle.distinct
          survivor).val := by
      rw [splicePairing_apply_val
        right hinvolutive hfixedPointFree
        first second hcycle.distinct survivor]
      by_cases hpairedFirst :
          right survivor.val = first
      · rw [ite_eq_left hpairedFirst]
        exact
          (erasePair_mul_apply_of_right_eq_first
            left right first second hcycle
            hfixedPointFree survivor
            hpairedFirst).symm
      · by_cases hpairedSecond :
          right survivor.val = second
        · rw [ite_eq_right hpairedFirst,
            ite_eq_left hpairedSecond]
          exact
            (erasePair_mul_apply_of_right_eq_second
              left right first second hcycle
              hfixedPointFree survivor
              hpairedSecond).symm
        · rw [ite_eq_right hpairedFirst,
            ite_eq_right hpairedSecond]
          exact
            (erasePair_mul_apply_of_right_ne
              left right first second hcycle
              survivor hpairedFirst
              hpairedSecond).symm

end Permutation

namespace PermutationSystem

open Permutation

variable {α : Type*}

/-- Remove a displayed two-dart rotation vertex and splice the two edge
partners across it. -/
noncomputable def suppressTwoDartVertex
    [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α)
    (hdistinct : first ≠ second) :
    PermutationSystem
      (PairSurvivor first second) where
  left :=
    erasePair system.left
      first second hdistinct
  right :=
    splicePairing system.right
      first second hdistinct

@[simp]
theorem suppressTwoDartVertex_left
    [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α)
    (hdistinct : first ≠ second) :
    (suppressTwoDartVertex
      system first second hdistinct).left =
        erasePair system.left
          first second hdistinct :=
  rfl

@[simp]
theorem suppressTwoDartVertex_right
    [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α)
    (hdistinct : first ≠ second) :
    (suppressTwoDartVertex
      system first second hdistinct).right =
        splicePairing system.right
          first second hdistinct :=
  rfl

/-- On the old carrier, the suppressed rotation is exactly successive
isolation of the two displayed darts. -/
theorem extendPairFixed_suppressTwoDartVertex_left
    [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α)
    (hdistinct : first ≠ second) :
    (extendPairFixed first second
      (suppressTwoDartVertex
        system first second hdistinct)).left =
      isolatePair system.left first second := by
  rw [extendPairFixed_left,
    suppressTwoDartVertex_left,
    Permutation.extendPairFixed_erasePair]

/-- On the old carrier, the suppressed pairing is successive isolation
after the interface transposition. -/
theorem extendPairFixed_suppressTwoDartVertex_right
    [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α)
    (hdistinct : first ≠ second) :
    (extendPairFixed first second
      (suppressTwoDartVertex
        system first second hdistinct)).right =
      isolatePair
        (Equiv.swap first second *
          system.right)
        first second := by
  rw [extendPairFixed_right,
    suppressTwoDartVertex_right]
  unfold splicePairing
  rw [Permutation.extendPairFixed_erasePair]

/-- Deleting the displayed two-cycle lowers the rotation-orbit count by
exactly one. -/
theorem suppressTwoDartVertex_left_orbitCount_add_one
    [Fintype α] [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α)
    (hcycle :
      IsDisplayedTwoCycle
        system.left first second) :
    orbitCount
        (suppressTwoDartVertex
          system first second
          hcycle.distinct).left +
        1 =
      orbitCount system.left := by
  exact hcycle.orbitCount_erasePair_add_one

/-- The suppressed system's product generator is direct two-point deletion
of the old product generator. -/
theorem suppressTwoDartVertex_mul_eq_erasePair
    [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α)
    (hcycle :
      IsDisplayedTwoCycle
        system.left first second)
    (hinvolutive :
      Function.Involutive system.right)
    (hfixedPointFree :
      ∀ point, system.right point ≠ point) :
    (suppressTwoDartVertex
          system first second
          hcycle.distinct).left *
        (suppressTwoDartVertex
          system first second
          hcycle.distinct).right =
      erasePair
        (system.left * system.right)
        first second hcycle.distinct := by
  exact
    Permutation.erasePair_mul_splicePairing
      system.left system.right
      first second hcycle
      hinvolutive hfixedPointFree

end PermutationSystem

end Undec.Core.Holant.Source
