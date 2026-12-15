module

public import Undec.Core.Holant.Source.CanonicalMapPermutations
public import Undec.Core.Holant.Source.PermutationOrbitQuotient
public import Undec.Core.Holant.Source.Substitution.MapSplice
public import Undec.Core.Holant.Source.Substitution.RotationSplice

/-!
# Face permutation exposed by boundary-pair gluing

The pairing and rotation surgery theorems determine a single permutation on
the surviving old flags.  Its steps are:

1. apply the uniform spliced edge pairing;
2. apply the old canonical rotation with the two selected boundary flags
   bypassed.

This module proves that canonical survivor compression intertwines that
permutation with the face permutation of the glued canonical map.  It also
records the resulting exact orbit-count identity.  No Euler, genus,
connectedness, or planarity conclusion is asserted here.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Undec.Core.Holant.Diagram

namespace ShapeCode

/-- Face permutation exposed on the old survivor carrier after gluing two
boundary flags. -/
noncomputable def splicedFacePermutation
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second) :
    Equiv.Perm
      (Permutation.PairSurvivor
        (code.boundaryFlag first)
        (code.boundaryFlag second)) :=
  let hflagDistinct :=
    code.selectedBoundaryFlags_ne
      hwellFormed first second hdistinct
  (Permutation.splicePairing
      (HalfEdge.pairingPermutation
        (code.structuralDiagram hwellFormed))
      (code.boundaryFlag first)
      (code.boundaryFlag second)
      hflagDistinct).trans
    (Permutation.erasePair
      (canonicalRotation code hwellFormed)
      (code.boundaryFlag first)
      (code.boundaryFlag second)
      hflagDistinct)

@[simp]
theorem splicedFacePermutation_apply
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second)
    (survivor :
      Permutation.PairSurvivor
        (code.boundaryFlag first)
        (code.boundaryFlag second)) :
    splicedFacePermutation
        code hwellFormed first second hdistinct survivor =
      Permutation.erasePair
        (canonicalRotation code hwellFormed)
        (code.boundaryFlag first)
        (code.boundaryFlag second)
        (code.selectedBoundaryFlags_ne
          hwellFormed first second hdistinct)
        (Permutation.splicePairing
          (HalfEdge.pairingPermutation
            (code.structuralDiagram hwellFormed))
          (code.boundaryFlag first)
          (code.boundaryFlag second)
          (code.selectedBoundaryFlags_ne
            hwellFormed first second hdistinct)
          survivor) :=
  rfl

/-- Canonical survivor compression intertwines the exposed face splice with
the face rotation of the glued canonical map. -/
theorem gluePair_faceRotation_intertwines_splice
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second)
    (survivor :
      Permutation.PairSurvivor
        (code.boundaryFlag first)
        (code.boundaryFlag second)) :
    (canonicalMap
      (code.gluePair hwellFormed first second hdistinct)
      (code.gluePair_wellFormed
        hwellFormed first second hdistinct)).faceRotation
        (code.survivingFlagEquiv hwellFormed
          first second hdistinct survivor) =
      code.survivingFlagEquiv hwellFormed
        first second hdistinct
        (splicedFacePermutation
          code hwellFormed first second hdistinct survivor) := by
  change
    canonicalRotation
        (code.gluePair hwellFormed first second hdistinct)
        (code.gluePair_wellFormed
          hwellFormed first second hdistinct)
        ((code.gluePair hwellFormed
          first second hdistinct).pairing
          (code.survivingFlagEquiv hwellFormed
            first second hdistinct survivor)) =
      code.survivingFlagEquiv hwellFormed
        first second hdistinct
        (splicedFacePermutation
          code hwellFormed first second hdistinct survivor)
  rw [gluePair_pairing_intertwines_splice,
    gluePair_rotation_intertwines_erasePair]
  rfl

/-- The glued canonical map's executable face count is exactly the
proof-side orbit count of the exposed survivor permutation. -/
theorem gluePair_faceCount_eq_splicedOrbitCount
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second) :
    (canonicalMap
      (code.gluePair hwellFormed first second hdistinct)
      (code.gluePair_wellFormed
        hwellFormed first second hdistinct)).faceCount =
      Permutation.orbitCount
        (splicedFacePermutation
          code hwellFormed first second hdistinct) := by
  let glued :=
    code.gluePair hwellFormed first second hdistinct
  let hglued :=
    code.gluePair_wellFormed
      hwellFormed first second hdistinct
  let gluedMap :=
    canonicalMap glued hglued
  let hgluedMap :
      gluedMap.WellFormed :=
    canonicalMap_wellFormed glued hglued
  rw [MapCode.faceCount_eq_orbitCount
    gluedMap hgluedMap]
  exact
    (Permutation.orbitCount_conj_equiv
      (code.survivingFlagEquiv hwellFormed
        first second hdistinct)
      (fun survivor => by
        dsimp only [gluedMap, glued]
        change
          code.survivingFlagEquiv hwellFormed
              first second hdistinct
              (splicedFacePermutation
                code hwellFormed first second
                  hdistinct survivor) =
            canonicalRotation
              (code.gluePair hwellFormed
                first second hdistinct)
              hglued
              ((code.gluePair hwellFormed
                first second hdistinct).pairing
                (code.survivingFlagEquiv hwellFormed
                  first second hdistinct survivor))
        exact
          (gluePair_faceRotation_intertwines_splice
            code hwellFormed first second
              hdistinct survivor).symm)).symm

/-- Full-old-carrier presentation of the exposed face splice, with the two
deleted boundary flags reinserted as displayed fixed points. -/
noncomputable def extendedSplicedFacePermutation
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second) :
    Equiv.Perm (Fin code.flagCount) :=
  Permutation.extendPairFixed
    (code.boundaryFlag first)
    (code.boundaryFlag second)
    (splicedFacePermutation
      code hwellFormed first second hdistinct)

/-- Exact full-carrier face equation: the two reinserted fixed points
account for precisely two additional permutation orbits. -/
theorem gluePair_faceCount_add_two_eq_extendedOrbitCount
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second) :
    (canonicalMap
      (code.gluePair hwellFormed first second hdistinct)
      (code.gluePair_wellFormed
        hwellFormed first second hdistinct)).faceCount + 2 =
      Permutation.orbitCount
        (extendedSplicedFacePermutation
          code hwellFormed first second hdistinct) := by
  rw [gluePair_faceCount_eq_splicedOrbitCount]
  exact
    Permutation.orbitCount_extendPairFixed
      (code.boundaryFlag first)
      (code.boundaryFlag second)
      (code.selectedBoundaryFlags_ne
        hwellFormed first second hdistinct)
      (splicedFacePermutation
        code hwellFormed first second hdistinct)

end ShapeCode

end Undec.Core.Holant.Source
