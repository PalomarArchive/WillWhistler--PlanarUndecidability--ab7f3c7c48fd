module

public import Undec.Core.Holant.Diagram.CodePresentation
public import Undec.Core.Holant.Source.CanonicalRotation
public import Undec.Core.Holant.Source.HalfEdgePairing
public import Undec.Core.Holant.Source.MapPermutations

/-!
# Permutation presentation of canonical shape maps

A well-formed ordered `ShapeCode` closes its distinguished boundary as one
canonical map vertex.  This module is the narrow adapter from that
construction to the neutral permutation-counting API:

* canonical-map well-formedness;
* its vertex permutation;
* its edge-pairing permutation;
* its face permutation;
* executable vertex and face counts as orbit counts.

These are representation equalities, not surgery results.  Keeping them
outside gluing and substitution means any topology audit can depend on the
canonical map without importing a particular source transformation.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Undec.Core.Holant.Diagram

namespace ShapeCode

/-- The canonical map of a well-formed shape is a well-formed
combinatorial map. -/
theorem canonicalMap_wellFormed
    (code : ShapeCode)
    (hwellFormed : code.WellFormed) :
    (canonicalMap code hwellFormed).WellFormed :=
  EmbeddedShapeCode.toMapCode_wellFormed
    (canonicalEmbeddedShapeCode_wellFormed
      code hwellFormed)

/-- The canonical map's proof-side vertex permutation is exactly canonical
rotation on the shape flags. -/
theorem canonicalMap_rotationPermutation_eq_canonicalRotation
    (code : ShapeCode)
    (hwellFormed : code.WellFormed) :
    (show Equiv.Perm (Fin code.flagCount) from
      (canonicalMap code hwellFormed).rotationPermutation
        (canonicalMap_wellFormed
          code hwellFormed)) =
      canonicalRotation code hwellFormed := by
  apply Equiv.ext
  intro flag
  rfl

/-- The canonical map's proof-side edge permutation is exactly the
structural half-edge pairing. -/
theorem canonicalMap_pairingPermutation_eq_structuralPairing
    (code : ShapeCode)
    (hwellFormed : code.WellFormed) :
    (show Equiv.Perm (Fin code.flagCount) from
      (canonicalMap code hwellFormed).pairingPermutation
        (canonicalMap_wellFormed
          code hwellFormed)) =
      HalfEdge.pairingPermutation
        (code.structuralDiagram hwellFormed) := by
  apply Equiv.ext
  intro flag
  rfl

/-- The canonical map's proof-side face permutation, displayed directly on
the shape's flag carrier, is canonical rotation after structural pairing.
-/
theorem canonicalMap_facePermutation_eq_rotation_mul_pairing
    (code : ShapeCode)
    (hwellFormed : code.WellFormed) :
    (show Equiv.Perm (Fin code.flagCount) from
      (canonicalMap code hwellFormed).facePermutation
        (canonicalMap_wellFormed
          code hwellFormed)) =
      canonicalRotation code hwellFormed *
        HalfEdge.pairingPermutation
          (code.structuralDiagram hwellFormed) := by
  apply Equiv.ext
  intro flag
  rfl

/-- Executable canonical-map vertex count is the orbit count of canonical
rotation. -/
theorem canonicalMap_vertexCount_eq_canonicalRotation_orbitCount
    (code : ShapeCode)
    (hwellFormed : code.WellFormed) :
    (canonicalMap code hwellFormed).vertexCount =
      Permutation.orbitCount
        (canonicalRotation code hwellFormed) := by
  rw [
    MapCode.vertexCount_eq_orbitCount
      (canonicalMap code hwellFormed)
      (canonicalMap_wellFormed
        code hwellFormed)
  ]
  congr 1
  exact
    canonicalMap_rotationPermutation_eq_canonicalRotation
      code hwellFormed

/-- Executable canonical-map face count is the orbit count of canonical
rotation after structural pairing. -/
theorem canonicalMap_faceCount_eq_rotation_mul_pairing_orbitCount
    (code : ShapeCode)
    (hwellFormed : code.WellFormed) :
    (canonicalMap code hwellFormed).faceCount =
      Permutation.orbitCount
        (canonicalRotation code hwellFormed *
          HalfEdge.pairingPermutation
            (code.structuralDiagram hwellFormed)) := by
  rw [
    MapCode.faceCount_eq_orbitCount
      (canonicalMap code hwellFormed)
      (canonicalMap_wellFormed
        code hwellFormed)
  ]
  congr 1
  exact
    canonicalMap_facePermutation_eq_rotation_mul_pairing
      code hwellFormed

end ShapeCode

end Undec.Core.Holant.Source
