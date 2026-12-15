module

public import Undec.Core.Holant.Problem.PlanarPottsRadialTypedFaceSteps
public import Undec.Core.Holant.Source.PermutationOrbitRestriction

/-!
# The two sides of radial tile faces

The face permutation of the full radial tile preserves the side of the
original blue cycle.  Outgoing and incoming blue darts therefore never
lie on the same face.  A red dart belongs to the outgoing side exactly
when its insertion was on side zero; every boundary leaf belongs to the
incoming side.

This separation is an all-width statement about the typed full tile.
It does not count the face orbits within either side.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open scoped Classical
open Undec.Core.Holant.Source.Permutation

/-- The side of the original blue cycle occupied by a full-tile dart.
`true` denotes an outgoing-blue face, and `false` an incoming-blue
face. -/
def radialTileFaceOutSide {k : ℕ} : RadialTileDart k → Bool
  | .inl (label, mode) =>
      if mode.val = 0 then true
      else if mode.val = 1 then false
      else !radialTileRedSide label
  | .inr _ => false

@[simp] theorem radialTileFaceOutSide_blueOut {k : ℕ}
    (label : RadialTileVertexLabel k) :
    radialTileFaceOutSide (.inl (label, 0)) = true := rfl

@[simp] theorem radialTileFaceOutSide_blueIn {k : ℕ}
    (label : RadialTileVertexLabel k) :
    radialTileFaceOutSide (.inl (label, 1)) = false := rfl

@[simp] theorem radialTileFaceOutSide_red {k : ℕ}
    (label : RadialTileVertexLabel k) :
    radialTileFaceOutSide (.inl (label, 2)) =
      !radialTileRedSide label := rfl

@[simp] theorem radialTileFaceOutSide_leaf {k : ℕ}
    (port : RadialBoundaryPort k) :
    radialTileFaceOutSide (.inr port) = false := rfl

/-- One face step cannot cross from one side of the blue cycle to the
other, even through an inserted internal red edge or boundary leaf. -/
theorem radialTileFaceOutSide_invariant (k : ℕ) (hk : 0 < k)
    (dart : RadialTileDart k) :
    radialTileFaceOutSide (radialTileFacePermutation k hk dart) =
      radialTileFaceOutSide dart := by
  rcases dart with ⟨label, mode⟩ | port
  · fin_cases mode
    · change radialTileFaceOutSide
          (radialTileFacePermutation k hk (.inl (label, 0))) =
          radialTileFaceOutSide (.inl (label, 0))
      rw [radialTileFace_blueOut]
      cases hside : radialTileRedSide
          (radialTileBlueNextLabel k hk label) <;>
        simp [radialTileFaceOutSide, radialTileLocalRotate, hside]
    · change radialTileFaceOutSide
          (radialTileFacePermutation k hk (.inl (label, 1))) =
          radialTileFaceOutSide (.inl (label, 1))
      rw [radialTileFace_blueIn]
      cases hside : radialTileRedSide
          ((radialTileBlueNextLabel k hk).symm label) <;>
        simp [radialTileFaceOutSide, radialTileLocalRotate, hside]
    · rcases label with port | ⟨site, side⟩
      · change radialTileFaceOutSide
            (radialTileFacePermutation k hk (.inl (.inl port, 2))) =
            radialTileFaceOutSide (.inl (.inl port, 2))
        rw [radialTileFace_boundaryRed]
        simp [radialTileFaceOutSide, radialTileRedSide]
      · cases side
        · change radialTileFaceOutSide
              (radialTileFacePermutation k hk
                (.inl (.inr (site, false), 2))) =
              radialTileFaceOutSide (.inl (.inr (site, false), 2))
          rw [radialTileFace_redNortheast]
          rw [← radialTileRedSide_same_internal site]
          cases hside : radialTileRedSide
              (.inr (site, false) : RadialTileVertexLabel k) <;>
            simp [radialTileFaceOutSide, radialTileLocalRotate, hside]
        · change radialTileFaceOutSide
              (radialTileFacePermutation k hk
                (.inl (.inr (site, true), 2))) =
              radialTileFaceOutSide (.inl (.inr (site, true), 2))
          rw [radialTileFace_redSouthwest]
          rw [radialTileRedSide_same_internal site]
          cases hside : radialTileRedSide
              (.inr (site, true) : RadialTileVertexLabel k) <;>
            simp [radialTileFaceOutSide, radialTileLocalRotate, hside]
  · rw [radialTileFace_leaf]
    simp [radialTileFaceOutSide]

/-- All darts of one face have the same blue-cycle side. -/
theorem radialTileFaceOutSide_eq_of_sameCycle
    (k : ℕ) (hk : 0 < k) (first second : RadialTileDart k)
    (hsame : (radialTileFacePermutation k hk).SameCycle first second) :
    radialTileFaceOutSide first = radialTileFaceOutSide second := by
  have hconstant := permutation_predicate_constant_on_orbit
    (radialTileFacePermutation k hk)
    (fun dart => radialTileFaceOutSide dart = true)
    (fun dart => by
      rw [radialTileFaceOutSide_invariant])
    first second hsame
  cases hfirst : radialTileFaceOutSide first <;>
    cases hsecond : radialTileFaceOutSide second <;>
    simp_all

/-- An outgoing blue dart and an incoming blue dart cannot share a
face of the full radial tile. -/
theorem radialTileFace_blueOut_not_sameCycle_blueIn
    (k : ℕ) (hk : 0 < k)
    (outLabel inLabel : RadialTileVertexLabel k) :
    ¬(radialTileFacePermutation k hk).SameCycle
      (.inl (outLabel, 0)) (.inl (inLabel, 1)) := by
  intro hsame
  have h := radialTileFaceOutSide_eq_of_sameCycle
    k hk _ _ hsame
  simp at h

/-- No boundary leaf lies on an outgoing-blue face. -/
theorem radialTileFace_leaf_not_sameCycle_blueOut
    (k : ℕ) (hk : 0 < k)
    (port : RadialBoundaryPort k)
    (label : RadialTileVertexLabel k) :
    ¬(radialTileFacePermutation k hk).SameCycle
      (.inr port) (.inl (label, 0)) := by
  intro hsame
  have h := radialTileFaceOutSide_eq_of_sameCycle
    k hk _ _ hsame
  simp at h

/-- The outgoing side is an invariant subtype of the face
permutation. -/
private theorem radialTileFaceOutSide_invariant_iff
    (k : ℕ) (hk : 0 < k) (dart : RadialTileDart k) :
    radialTileFaceOutSide (radialTileFacePermutation k hk dart) = true ↔
      radialTileFaceOutSide dart = true := by
  rw [radialTileFaceOutSide_invariant]

private theorem radialTileFaceInSide_invariant_iff
    (k : ℕ) (hk : 0 < k) (dart : RadialTileDart k) :
    (¬radialTileFaceOutSide (radialTileFacePermutation k hk dart) = true) ↔
      ¬radialTileFaceOutSide dart = true :=
  not_congr (radialTileFaceOutSide_invariant_iff k hk dart)

/-- Restriction of the full face permutation to its outgoing-blue
side. -/
noncomputable def radialTileOutFacePermutation (k : ℕ) (hk : 0 < k) :
    Equiv.Perm
      {dart : RadialTileDart k // radialTileFaceOutSide dart = true} :=
  (radialTileFacePermutation k hk).subtypePerm
    (p := fun dart => radialTileFaceOutSide dart = true)
    (by exact radialTileFaceOutSide_invariant_iff k hk)

/-- Restriction to the complementary side, containing all incoming
blue darts and every boundary leaf. -/
noncomputable def radialTileInFacePermutation (k : ℕ) (hk : 0 < k) :
    Equiv.Perm
      {dart : RadialTileDart k //
        ¬radialTileFaceOutSide dart = true} :=
  (radialTileFacePermutation k hk).subtypePerm
    (p := fun dart => ¬radialTileFaceOutSide dart = true)
    (by exact radialTileFaceInSide_invariant_iff k hk)

theorem radialTileFace_sameCycle_next
    (k : ℕ) (hk : 0 < k) (dart : RadialTileDart k) :
    (radialTileFacePermutation k hk).SameCycle dart
      (radialTileFacePermutation k hk dart) :=
  Equiv.Perm.sameCycle_apply_right.mpr
    (Equiv.Perm.SameCycle.refl _ _)

/-- Every face orbit of the full tile contains a blue dart. The
boundary red and leaf darts reach an incoming blue dart, while an
internal red dart reaches one blue direction in a single step. -/
theorem radialTileFace_every_orbit_has_blue
    (k : ℕ) (hk : 0 < k) (dart : RadialTileDart k) :
    ∃ label : RadialTileVertexLabel k,
      (radialTileFacePermutation k hk).SameCycle
          dart (.inl (label, 0)) ∨
        (radialTileFacePermutation k hk).SameCycle
          dart (.inl (label, 1)) := by
  rcases dart with ⟨label, mode⟩ | port
  · fin_cases mode
    · exact ⟨label, Or.inl (Equiv.Perm.SameCycle.refl _ _)⟩
    · exact ⟨label, Or.inr (Equiv.Perm.SameCycle.refl _ _)⟩
    · rcases label with port | ⟨site, side⟩
      · have hred := radialTileFace_sameCycle_next k hk
          (.inl (.inl port, 2))
        have hleaf := radialTileFace_sameCycle_next k hk
          (.inr port)
        rw [radialTileFace_boundaryRed] at hred
        rw [radialTileFace_leaf] at hleaf
        exact ⟨.inl port, Or.inr (hred.trans hleaf)⟩
      · cases side
        · have hred := radialTileFace_sameCycle_next k hk
            (.inl (.inr (site, false), 2))
          rw [radialTileFace_redNortheast] at hred
          cases hside : radialTileRedSide
              (.inr (site, true) : RadialTileVertexLabel k)
          · exact ⟨.inr (site, true), Or.inl (by
              simpa [radialTileLocalRotate, hside] using hred)⟩
          · exact ⟨.inr (site, true), Or.inr (by
              simpa [radialTileLocalRotate, hside] using hred)⟩
        · have hred := radialTileFace_sameCycle_next k hk
            (.inl (.inr (site, true), 2))
          rw [radialTileFace_redSouthwest] at hred
          cases hside : radialTileRedSide
              (.inr (site, false) : RadialTileVertexLabel k)
          · exact ⟨.inr (site, false), Or.inl (by
              simpa [radialTileLocalRotate, hside] using hred)⟩
          · exact ⟨.inr (site, false), Or.inr (by
              simpa [radialTileLocalRotate, hside] using hred)⟩
  · have hleaf := radialTileFace_sameCycle_next k hk (.inr port)
    rw [radialTileFace_leaf] at hleaf
    exact ⟨.inl port, Or.inr hleaf⟩

/-- Every outgoing-side face has an outgoing blue representative. -/
theorem radialTileFace_out_orbit_has_blueOut
    (k : ℕ) (hk : 0 < k) (dart : RadialTileDart k)
    (hout : radialTileFaceOutSide dart = true) :
    ∃ label : RadialTileVertexLabel k,
      (radialTileFacePermutation k hk).SameCycle
        dart (.inl (label, 0)) := by
  obtain ⟨label, hblue | hblue⟩ :=
    radialTileFace_every_orbit_has_blue k hk dart
  · exact ⟨label, hblue⟩
  · have hside := radialTileFaceOutSide_eq_of_sameCycle
      k hk dart (.inl (label, 1)) hblue
    simp [hout] at hside

/-- Every incoming-side face has an incoming blue representative. -/
theorem radialTileFace_in_orbit_has_blueIn
    (k : ℕ) (hk : 0 < k) (dart : RadialTileDart k)
    (hin : radialTileFaceOutSide dart = false) :
    ∃ label : RadialTileVertexLabel k,
      (radialTileFacePermutation k hk).SameCycle
        dart (.inl (label, 1)) := by
  obtain ⟨label, hblue | hblue⟩ :=
    radialTileFace_every_orbit_has_blue k hk dart
  · have hside := radialTileFaceOutSide_eq_of_sameCycle
      k hk dart (.inl (label, 0)) hblue
    simp [hin] at hside
  · exact ⟨label, hblue⟩

end Undec.Core.Holant.Problem
