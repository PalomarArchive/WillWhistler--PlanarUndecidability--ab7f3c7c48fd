module

public import Undec.Core.Holant.Problem.PlanarPottsVertexCornerJoin
public import Undec.Core.Holant.Source.MapVertexCornerJoinPlanarTrace

/-!
# Port joins in a disconnected planar map

The connected `PlanarPottsInput` cannot describe an intermediate with
several host components.  This fixed-carrier input retains componentwise
planarity.  One join is certified either between components or on one face;
the colouring law is the same factor-one vertex-identification law in both
cases.  Connectivity is required only when converting the final stage back
to an official plane Potts input.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

/-- A possibly disconnected componentwise planar map on a fixed dart set. -/
structure FixedPlanarPottsForestInput (darts : ℕ) where
  rotation : Fin darts → Fin darts
  pairing : Fin darts → Fin darts
  planar : ({ dartCount := darts, rotation, pairing } : MapCode).IsPlanar

namespace FixedPlanarPottsForestInput

def toCode {darts : ℕ} (input : FixedPlanarPottsForestInput darts) : MapCode :=
  { dartCount := darts, rotation := input.rotation, pairing := input.pairing }

theorem wellFormed {darts : ℕ} (input : FixedPlanarPottsForestInput darts) :
    input.toCode.WellFormed := input.planar.1

/-- A connected nonempty final forest stage is an official plane input. -/
def toPlaneInput {darts : ℕ} (input : FixedPlanarPottsForestInput darts)
    (hconnected : input.toCode.Connected) (hpositive : 0 < darts) :
    PlanarPottsInput :=
  ⟨input.toCode,
    (input.toCode.isPlanar_iff_isPlane_of_connected hconnected hpositive).mp
      input.planar⟩

/-- The two local topological resources for a port join.  The first
alternative joins different components; the second splits one face while
joining distinct vertex cycles. -/
def JoinResource {darts : ℕ} (input : FixedPlanarPottsForestInput darts)
    (first second : Fin darts) : Prop :=
  (¬ (input.toCode.componentPermutationSystem input.wellFormed).Connected
      (input.rotation first) (input.rotation second)) ∨
    (¬ (input.toCode.rotationPermutation input.wellFormed).SameCycle
        first second ∧
      (input.toCode.facePermutation input.wellFormed).SameCycle
        (input.rotation first) (input.rotation second))

theorem separate_of_resource {darts : ℕ}
    (input : FixedPlanarPottsForestInput darts)
    (first second : Fin darts)
    (resource : input.JoinResource first second) :
    ¬ (input.toCode.rotationPermutation input.wellFormed).SameCycle
      first second := by
  rcases resource with hcomponents | ⟨hvertices, _⟩
  · intro hvertices
    let rotation := input.toCode.rotationPermutation input.wellFormed
    let system := input.toCode.componentPermutationSystem input.wellFormed
    have hfirst : rotation.SameCycle first (rotation first) :=
      (Equiv.Perm.sameCycle_apply_right).mpr
        (Equiv.Perm.SameCycle.refl rotation first)
    have hsecond : rotation.SameCycle second (rotation second) :=
      (Equiv.Perm.sameCycle_apply_right).mpr
        (Equiv.Perm.SameCycle.refl rotation second)
    have htargets : rotation.SameCycle
        (input.rotation first) (input.rotation second) := by
      change rotation.SameCycle (rotation first) (rotation second)
      exact (hfirst.symm.trans hvertices).trans hsecond
    exact hcomponents (system.connected_of_left_sameCycle htargets)
  · exact hvertices

/-- One certified planar join on the unchanged dart carrier. -/
def join {darts : ℕ} (input : FixedPlanarPottsForestInput darts)
    (first second : Fin darts)
    (resource : input.JoinResource first second) :
    FixedPlanarPottsForestInput darts := by
  let code := input.toCode.joinVertexCorners first second
  have hplanar : code.IsPlanar := by
    rcases resource with hcomponents | ⟨hvertices, hface⟩
    · exact input.toCode.joinVertexCorners_isPlanar_of_not_connected
        input.planar first second hcomponents
    · exact input.toCode.joinVertexCorners_isPlanar_of_sameFace
        input.planar first second hvertices hface
  exact ⟨code.rotation, code.pairing, hplanar⟩

@[simp] theorem join_toCode {darts : ℕ}
    (input : FixedPlanarPottsForestInput darts)
    (first second : Fin darts)
    (resource : input.JoinResource first second) :
    (input.join first second resource).toCode =
      input.toCode.joinVertexCorners first second := rfl

/-- A cross-component join and a same-face join impose exactly the same
one equality on proper colourings. -/
theorem properThreeColouring_join_iff {darts : ℕ}
    (input : FixedPlanarPottsForestInput darts)
    (first second : Fin darts)
    (resource : input.JoinResource first second)
    (colour : Fin darts → Fin 3) :
    ProperThreeColouring (input.join first second resource).toCode colour ↔
      ProperThreeColouring input.toCode colour ∧
        colour first = colour second := by
  change ProperThreeColouring
      (input.toCode.joinVertexCorners first second) colour ↔ _
  exact properThreeColouring_joinVertexCorners_iff input.toCode
    input.wellFormed first second
    (input.separate_of_resource first second resource) colour

end FixedPlanarPottsForestInput
end Undec.Core.Holant.Problem
