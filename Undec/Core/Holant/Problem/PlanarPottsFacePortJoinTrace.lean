module

public import Undec.Core.Holant.Problem.PlanarPottsFacePortColouringIff
public import Undec.Core.Holant.Problem.PlanarPottsPendantWordSize
public import Mathlib.Tactic

/-!
# Finite certified face-port joins

Each instruction names two ports in its *current* plane map and supplies
both resources needed by `joinFacePortsPlanarPottsInput`. All stages have
one fixed dart carrier, because a face-port join changes only the rotation
permutation. This exposes the exact conjunction of colour equalities
imposed by any finite sequence of actual planar joins.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

/-- A finite trace of actual certified planar face-port joins on one
fixed dart carrier. This does not assert that arbitrary pairs of ports
can be routed through one face. -/
structure FacePortJoinTrace (steps dartCount : ℕ) where
  stage : ℕ → PlanarPottsInput
  size : ∀ index, (stage index).val.dartCount = dartCount
  left : ∀ index, index < steps → Fin (stage index).val.dartCount
  right : ∀ index, index < steps → Fin (stage index).val.dartCount
  separate : ∀ index, (hindex : index < steps) →
    ¬((stage index).val.rotationPermutation (stage index).property.1).SameCycle
      (left index hindex) (right index hindex)
  sameFace : ∀ index, (hindex : index < steps) →
    ((stage index).val.facePermutation (stage index).property.1).SameCycle
      (left index hindex) (right index hindex)
  next : ∀ index, (hindex : index < steps) →
    stage (index + 1) =
      joinFacePortsPlanarPottsInput (stage index)
        (left index hindex) (right index hindex)
        (separate index hindex) (sameFace index hindex)

namespace FacePortJoinTrace

def colourAt {steps dartCount : ℕ}
    (trace : FacePortJoinTrace steps dartCount)
    (index : ℕ) (colour : Fin dartCount → Fin 3) :
    Fin (trace.stage index).val.dartCount → Fin 3 :=
  fun dart => colour (Fin.cast (trace.size index) dart)

def portEquality {steps dartCount : ℕ}
    (trace : FacePortJoinTrace steps dartCount)
    (index : ℕ) (hindex : index < steps)
    (colour : Fin dartCount → Fin 3) : Prop :=
  colourAt trace index colour (trace.left index hindex) =
    colourAt trace index colour (trace.right index hindex)

private theorem proper_cast_eq_of_input_eq
    (dartCount : ℕ) (first second : PlanarPottsInput)
    (hfirst : first.val.dartCount = dartCount)
    (hsecond : second.val.dartCount = dartCount)
    (heq : first = second) (colour : Fin dartCount → Fin 3) :
    ProperThreeColouring first.val
        (fun dart => colour (Fin.cast hfirst dart)) ↔
      ProperThreeColouring second.val
        (fun dart => colour (Fin.cast hsecond dart)) := by
  subst second
  have hproof : hfirst = hsecond := Subsingleton.elim _ _
  subst hsecond
  rfl

theorem proper_step {steps dartCount : ℕ}
    (trace : FacePortJoinTrace steps dartCount)
    (index : ℕ) (hindex : index < steps)
    (colour : Fin dartCount → Fin 3) :
    ProperThreeColouring (trace.stage (index + 1)).val
        (colourAt trace (index + 1) colour) ↔
      ProperThreeColouring (trace.stage index).val
          (colourAt trace index colour) ∧
        portEquality trace index hindex colour := by
  let joined := joinFacePortsPlanarPottsInput (trace.stage index)
    (trace.left index hindex) (trace.right index hindex)
    (trace.separate index hindex) (trace.sameFace index hindex)
  have hsizeJoined : joined.val.dartCount = dartCount := by
    exact trace.size index
  have hbridge := proper_cast_eq_of_input_eq dartCount
    (trace.stage (index + 1)) joined (trace.size (index + 1))
    hsizeJoined (trace.next index hindex) colour
  have hcast :
      (fun dart => colour (Fin.cast hsizeJoined dart)) =
        colourAt trace index colour := by
    funext dart
    apply congrArg colour
    apply Fin.ext
    rfl
  change ProperThreeColouring (trace.stage (index + 1)).val
      (fun dart => colour (Fin.cast (trace.size (index + 1)) dart)) ↔
    ProperThreeColouring (trace.stage index).val
      (colourAt trace index colour) ∧ portEquality trace index hindex colour
  rw [hbridge, hcast]
  exact properThreeColouring_joinFacePorts_iff
    (trace.stage index) (trace.left index hindex)
    (trace.right index hindex) (trace.separate index hindex)
    (trace.sameFace index hindex) _

/-- Every intermediate colouring is exactly an initial colouring that
satisfies the equalities at all preceding certified joins. -/
theorem proper_prefix {steps dartCount : ℕ}
    (trace : FacePortJoinTrace steps dartCount)
    (index : ℕ) (hindex : index ≤ steps)
    (colour : Fin dartCount → Fin 3) :
    ProperThreeColouring (trace.stage index).val
        (colourAt trace index colour) ↔
      ProperThreeColouring (trace.stage 0).val
          (colourAt trace 0 colour) ∧
        ∀ earlier (hearlier : earlier < steps), earlier < index →
          portEquality trace earlier hearlier colour := by
  induction index with
  | zero =>
      simp
  | succ index ih =>
      have hstep : index < steps := Nat.lt_of_succ_le hindex
      rw [trace.proper_step index hstep colour,
        ih (Nat.le_of_lt hstep)]
      constructor
      · rintro ⟨⟨hproper, hprior⟩, hnow⟩
        refine ⟨hproper, ?_⟩
        intro earlier hearlier hbefore
        by_cases hlt : earlier < index
        · exact hprior earlier hearlier hlt
        · have heq : earlier = index := by omega
          subst earlier
          exact hnow
      · rintro ⟨hproper, hall⟩
        refine ⟨⟨hproper, ?_⟩, ?_⟩
        · intro earlier hearlier hbefore
          exact hall earlier hearlier (by omega)
        · exact hall index hstep (by omega)

private def fixedColourEquiv {sourceCount targetCount : ℕ}
    (hcount : sourceCount = targetCount) :
    (Fin targetCount → Fin 3) ≃ (Fin sourceCount → Fin 3) :=
  Equiv.arrowCongr (finCongr hcount).symm (Equiv.refl (Fin 3))

private theorem fixedColourEquiv_apply
    {sourceCount targetCount : ℕ}
    (hcount : sourceCount = targetCount)
    (colour : Fin targetCount → Fin 3) :
    fixedColourEquiv hcount colour =
      fun dart => colour (Fin.cast hcount dart) := by
  funext dart
  apply congrArg colour
  apply Fin.ext
  rfl

/-- The final planar map counts precisely initial proper colourings
satisfying every certified equality, with no multiplicity factor. -/
theorem count_final {steps dartCount : ℕ}
    (trace : FacePortJoinTrace steps dartCount) :
    planarThreeColouringCount (trace.stage steps) =
      ∑ colour : Fin dartCount → Fin 3,
        if ProperThreeColouring (trace.stage 0).val
              (colourAt trace 0 colour) ∧
            (∀ earlier (hearlier : earlier < steps),
              portEquality trace earlier hearlier colour)
        then 1 else 0 := by
  classical
  let e := fixedColourEquiv (trace.size steps)
  unfold planarThreeColouringCount
  calc
    (∑ current : Fin (trace.stage steps).val.dartCount → Fin 3,
      if ProperThreeColouring (trace.stage steps).val current
      then (1 : ℕ) else 0) =
        ∑ colour : Fin dartCount → Fin 3,
          if ProperThreeColouring (trace.stage steps).val (e colour)
          then 1 else 0 := by
        exact (Equiv.sum_comp e
          (fun current => if ProperThreeColouring
            (trace.stage steps).val current then (1 : ℕ) else 0)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro colour _
      rw [fixedColourEquiv_apply]
      change (if ProperThreeColouring (trace.stage steps).val
          (colourAt trace steps colour) then (1 : ℕ) else 0) = _
      have hprefix := trace.proper_prefix steps le_rfl colour
      have hiff :
          ProperThreeColouring (trace.stage steps).val
              (colourAt trace steps colour) ↔
            ProperThreeColouring (trace.stage 0).val
                (colourAt trace 0 colour) ∧
              ∀ earlier (hearlier : earlier < steps),
                portEquality trace earlier hearlier colour := by
        constructor
        · intro hproper
          obtain ⟨hstart, hall⟩ := hprefix.mp hproper
          exact ⟨hstart, fun earlier hearlier =>
            hall earlier hearlier hearlier⟩
        · rintro ⟨hstart, hall⟩
          exact hprefix.mpr ⟨hstart, fun earlier hearlier _ =>
            hall earlier hearlier⟩
      exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)

/-- All intermediate complete public words retain the source's
quadratic dart-count bound, since face joins add no darts. -/
theorem stage_publicWord_length_le_source
    {steps dartCount : ℕ}
    (trace : FacePortJoinTrace steps dartCount) (index : ℕ) :
    (encodePlanarPottsInput (trace.stage index)).length ≤
      2 * ((encodePlanarPottsInput (trace.stage 0)).length + 1) ^ 2 + 4 := by
  have hword := encodePlanarPottsInput_length_le_dartCount
    (trace.stage index)
  have hsource := dartCount_le_encodePlanarPottsInput_length
    (trace.stage 0)
  rw [trace.size index] at hword
  rw [trace.size 0] at hsource
  have hsq : (dartCount + 1) ^ 2 ≤
      ((encodePlanarPottsInput (trace.stage 0)).length + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) _
  omega

end FacePortJoinTrace

end Undec.Core.Holant.Problem
