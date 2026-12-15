module

public import Undec.Core.Holant.Bridge.SuperShadowFaceBoundaryPolar
public import Undec.Core.Holant.Bridge.SuperShadowFaceCut

/-!
# From face-boundary orthogonality to planar Koszul additivity

The local face-boundary sign law is unconditional. The separate
topological input is that every even edge flow is a cut of face
orbits, as supplied by componentwise planar cycle-cut duality after
identifying the code's rows with rotation-system vertices.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement Undec.Core.Holant.Core
open Undec.Core.Holant.Algorithm.Pfaffian
open Undec.Core.Holant.Source.Permutation
open scoped Classical

noncomputable section

def rawFaceSource (code : RawCode)
    (rotation : Equiv.Perm (Dart code))
    (edge : Fin code.edgeCount) :
    OrbitQuotient (facePerm code rotation) :=
  ⟦(edge, false)⟧

def rawFaceTarget (code : RawCode)
    (rotation : Equiv.Perm (Dart code))
    (edge : Fin code.edgeCount) :
    OrbitQuotient (facePerm code rotation) :=
  ⟦(edge, true)⟧

/-- The two descriptions of one elementary raw face cut coincide. -/
theorem rawUnitFaceCut_eq_unitFaceCut
    (code : RawCode)
    (rotation : Equiv.Perm (Dart code))
    (face : OrbitQuotient (facePerm code rotation)) :
    rawUnitFaceCut code rotation face =
      unitFaceCut (rawFaceSource code rotation)
        (rawFaceTarget code rotation) face := by
  funext edge
  rw [unitFaceCut_apply]
  rfl

/-- If the planar cycle-cut range theorem has been transported to the
code's own dart type and row-incidence subspace, then its literal
Koszul phase is additive on all even flows. -/
theorem koszulAdditive_of_rawFaceCutRange
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation)
    (hrange : LinearMap.range
        (endpointCutMap (rawFaceSource code rotation)
          (rawFaceTarget code rotation)) =
      evenEdgeFlows code) :
    KoszulAdditiveOnEvenFlows code := by
  have hunitEven
      (face : OrbitQuotient (facePerm code rotation)) :
      unitFaceCut (rawFaceSource code rotation)
        (rawFaceTarget code rotation) face ∈ evenEdgeFlows code := by
    rw [← hrange]
    exact ⟨Pi.single face (1 : ZMod 2), rfl⟩
  have hunit
      (first second : OrbitQuotient (facePerm code rotation)) :
      koszulPolar code
        (unitFaceCut (rawFaceSource code rotation)
          (rawFaceTarget code rotation) first)
        (unitFaceCut (rawFaceSource code rotation)
          (rawFaceTarget code rotation) second) = 0 := by
    rw [← rawUnitFaceCut_eq_unitFaceCut code rotation second]
    exact koszulPolar_rawUnitFaceCut_eq_zero
      code hleft hright rotation hrotation
      _ (hunitEven first) second
  apply (koszulAdditive_iff_polarVanishes code).2
  intro first second
  have hfirst : first.val ∈ LinearMap.range
      (endpointCutMap (rawFaceSource code rotation)
        (rawFaceTarget code rotation)) := by
    rw [hrange]
    exact first.property
  have hsecond : second.val ∈ LinearMap.range
      (endpointCutMap (rawFaceSource code rotation)
        (rawFaceTarget code rotation)) := by
    rw [hrange]
    exact second.property
  obtain ⟨firstFaces, hfirstFaces⟩ := hfirst
  obtain ⟨secondFaces, hsecondFaces⟩ := hsecond
  rw [← hfirstFaces, ← hsecondFaces]
  exact faceCutPolar_zero_of_unitFaceCuts code
    (rawFaceSource code rotation) (rawFaceTarget code rotation)
    hunit firstFaces secondFaces

end
end Undec.Core.Holant.Bridge
