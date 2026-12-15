module

public import Undec.Core.Holant.Bridge.SuperShadowFaceCutPolar
public import Undec.Core.Holant.Bridge.ChallengePlanarity
public import Undec.Core.Holant.Source.PermutationOrbitQuotient

/-!
# Boolean darts as a row/flag permutation system

The challenge's two Boolean darts per edge are the two `Fin 2` flags
used by the componentwise planar cycle-cut theorem. This file gives
the exact transport of rotations, pairings, and face orbits.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement Undec.Core.Holant.Core
open Undec.Core.Holant.Source Undec.Core.Holant.Source.Permutation
open Undec.Core.Holant.Algorithm.Pfaffian
open scoped Classical

/-- The flag relabelling is false ↔ 0 and true ↔ 1. -/
def rawFlagEquiv (code : RawCode) :
    Dart code ≃ Fin code.edgeCount × Fin 2 :=
  Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm

@[simp] theorem rawFlagEquiv_false (code : RawCode)
    (edge : Fin code.edgeCount) :
    rawFlagEquiv code (edge, false) = (edge, 0) := rfl

@[simp] theorem rawFlagEquiv_true (code : RawCode)
    (edge : Fin code.edgeCount) :
    rawFlagEquiv code (edge, true) = (edge, 1) := rfl

/-- The exact row/flag system corresponding to a challenge rotation. -/
def rawFlagSystem (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) :
    PermutationSystem (Fin code.edgeCount × Fin 2) where
  left := transportPerm (rawFlagEquiv code) rotation
  right := transportPerm (rawFlagEquiv code) (flipPerm code)

theorem rawFlagSystem_rotation (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) (dart : Dart code) :
    (rawFlagSystem code rotation).left (rawFlagEquiv code dart) =
      rawFlagEquiv code (rotation dart) := by
  simp [rawFlagSystem, transportPerm]

theorem rawFlagSystem_pairing (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) (dart : Dart code) :
    (rawFlagSystem code rotation).right (rawFlagEquiv code dart) =
      rawFlagEquiv code (flipDart dart) := by
  simp [rawFlagSystem, transportPerm, flipPerm]

theorem rawFlagSystem_flag (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) :
    ∀ edge flag,
      (rawFlagSystem code rotation).right (edge, flag) =
        (edge, Equiv.swap 0 1 flag) := by
  intro edge flag
  fin_cases flag
  · simpa [flipDart, Equiv.swap_apply_left] using
      rawFlagSystem_pairing code rotation (edge, false)
  · simpa [flipDart, Equiv.swap_apply_right] using
      rawFlagSystem_pairing code rotation (edge, true)

theorem rawFlagSystem_faceStep (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) (dart : Dart code) :
    ((rawFlagSystem code rotation).left *
      (rawFlagSystem code rotation).right)
        (rawFlagEquiv code dart) =
      rawFlagEquiv code (facePerm code rotation dart) := by
  rw [Equiv.Perm.mul_apply,
    rawFlagSystem_pairing, rawFlagSystem_rotation]
  rfl

/-- Face cycles are unchanged by the Boolean-to-`Fin 2` flag
relabelling. -/
noncomputable def rawFaceOrbitEquiv (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) :
    OrbitQuotient (facePerm code rotation) ≃
      FaceOrbit (rawFlagSystem code rotation) :=
  Quotient.congr (rawFlagEquiv code)
    (fun first second =>
      sameCycle_congr (rawFlagEquiv code)
        (fun dart => (rawFlagSystem_faceStep code rotation dart).symm)
        first second)

@[simp] theorem rawFaceOrbitEquiv_mk (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) (dart : Dart code) :
    rawFaceOrbitEquiv code rotation
        (⟦dart⟧ : OrbitQuotient (facePerm code rotation)) =
      (⟦rawFlagEquiv code dart⟧ :
        FaceOrbit (rawFlagSystem code rotation)) := rfl

@[simp] theorem rawFaceOrbitEquiv_source (code : RawCode)
    (rotation : Equiv.Perm (Dart code))
    (edge : Fin code.edgeCount) :
    rawFaceOrbitEquiv code rotation
        (rawFaceSource code rotation edge) =
      rowFaceSource (rawFlagSystem code rotation) edge := by
  simp [rawFaceSource, rowFaceSource, faceSource]

@[simp] theorem rawFaceOrbitEquiv_target (code : RawCode)
    (rotation : Equiv.Perm (Dart code))
    (edge : Fin code.edgeCount) :
    rawFaceOrbitEquiv code rotation
        (rawFaceTarget code rotation edge) =
      rowFaceTarget (rawFlagSystem code rotation) edge := by
  simp [rawFaceTarget, rowFaceTarget, faceTarget,
    rawFlagSystem_flag]

/-- A face marking has the same edge cut before and after changing the
flag representation. -/
theorem rowFaceCut_eq_rawFaceCut (code : RawCode)
    (rotation : Equiv.Perm (Dart code))
    (faceBits : FaceOrbit (rawFlagSystem code rotation) → ZMod 2) :
    endpointCutMap
        (rowFaceSource (rawFlagSystem code rotation))
        (rowFaceTarget (rawFlagSystem code rotation)) faceBits =
      endpointCutMap (rawFaceSource code rotation)
        (rawFaceTarget code rotation)
        (faceBits ∘ rawFaceOrbitEquiv code rotation) := by
  funext edge
  simp [endpointCutMap_apply, Function.comp_def]

/-- The two face-cut operators have exactly the same range in the
edge-bit space. -/
theorem rawFaceCutRange_eq_rowFaceCutRange (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) :
    LinearMap.range
        (endpointCutMap (rawFaceSource code rotation)
          (rawFaceTarget code rotation)) =
      LinearMap.range
        (endpointCutMap
          (rowFaceSource (rawFlagSystem code rotation))
          (rowFaceTarget (rawFlagSystem code rotation))) := by
  ext bits
  constructor
  · rintro ⟨rawBits, hbits⟩
    let systemBits : FaceOrbit (rawFlagSystem code rotation) →
        ZMod 2 :=
      rawBits ∘ (rawFaceOrbitEquiv code rotation).symm
    refine ⟨systemBits, ?_⟩
    rw [rowFaceCut_eq_rawFaceCut]
    have hcomp : systemBits ∘ rawFaceOrbitEquiv code rotation =
        rawBits := by
      funext face
      simp [systemBits]
    rw [hcomp]
    exact hbits
  · rintro ⟨systemBits, hbits⟩
    refine ⟨systemBits ∘ rawFaceOrbitEquiv code rotation, ?_⟩
    rw [← rowFaceCut_eq_rawFaceCut]
    exact hbits

/-- Componentwise Euler duality supplies the raw face-cut range,
provided the row parity equations have been identified with vertex
incidence in this transported flag system. -/
theorem rawFaceCutRange_eq_evenEdgeFlows_of_flagEuler
    (code : RawCode)
    (rotation : Equiv.Perm (Dart code))
    (hEuler :
      Fintype.card (OrbitQuotient (rawFlagSystem code rotation).left) +
        Fintype.card (FaceOrbit (rawFlagSystem code rotation)) =
          code.edgeCount +
            2 * Fintype.card
              (rawFlagSystem code rotation).ComponentQuotient)
    (hvertex : evenEdgeFlows code =
      LinearMap.ker
        (edgeParityMap
          (rowVertexSource (rawFlagSystem code rotation))
          (rowVertexTarget (rawFlagSystem code rotation)))) :
    LinearMap.range
        (endpointCutMap (rawFaceSource code rotation)
          (rawFaceTarget code rotation)) =
      evenEdgeFlows code := by
  rw [rawFaceCutRange_eq_rowFaceCutRange]
  have hEuler' :
      Fintype.card (OrbitQuotient (rawFlagSystem code rotation).left) +
        Fintype.card (FaceOrbit (rawFlagSystem code rotation)) =
          Fintype.card (Fin code.edgeCount) +
            2 * Fintype.card
              (rawFlagSystem code rotation).ComponentQuotient := by
    simpa using hEuler
  rw [rowFaceCutRange_eq_vertexCycleKernel_of_componentEuler
    (rawFlagSystem code rotation)
    (rawFlagSystem_flag code rotation) hEuler']
  exact hvertex.symm

/-- The literal Koszul sign is additive on even edge flows under the
same explicit componentwise Euler and vertex-incidence hypotheses. -/
theorem koszulAdditive_of_flagEuler
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation)
    (hEuler :
      Fintype.card (OrbitQuotient (rawFlagSystem code rotation).left) +
        Fintype.card (FaceOrbit (rawFlagSystem code rotation)) =
          code.edgeCount +
            2 * Fintype.card
              (rawFlagSystem code rotation).ComponentQuotient)
    (hvertex : evenEdgeFlows code =
      LinearMap.ker
        (edgeParityMap
          (rowVertexSource (rawFlagSystem code rotation))
          (rowVertexTarget (rawFlagSystem code rotation)))) :
    KoszulAdditiveOnEvenFlows code :=
  koszulAdditive_of_rawFaceCutRange code hleft hright rotation
    hrotation
    (rawFaceCutRange_eq_evenEdgeFlows_of_flagEuler
      code rotation hEuler hvertex)

end Undec.Core.Holant.Bridge
