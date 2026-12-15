module

public import Undec.Core.Holant.Source.OrbitCountBridge

/-!
# Permutation presentation of finite combinatorial maps

Well-formed numeric map tables determine genuine finite permutations for
the vertex rotation, edge pairing, and face rotation.  This module provides
those proof-side presentations and identifies the executable vertex and face
counts with their permutation orbit counts.

The declarations form the narrow bridge consumed by later face-splicing and
map-relabeling proofs.  They do not alter the executable source format or
assert any planarity-preservation theorem.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.MapCode

/-- The vertex-rotation table of a well-formed map as a permutation. -/
noncomputable def rotationPermutation
    (code : MapCode) (hwellFormed : code.WellFormed) :
    Equiv.Perm (Fin code.dartCount) :=
  Equiv.ofBijective code.rotation
    hwellFormed.1

@[simp]
theorem rotationPermutation_apply
    (code : MapCode) (hwellFormed : code.WellFormed)
    (dart : Fin code.dartCount) :
    code.rotationPermutation hwellFormed dart =
      code.rotation dart :=
  rfl

/-- The fixed-point-free edge involution of a well-formed map as a
permutation. -/
def pairingPermutation
    (code : MapCode) (hwellFormed : code.WellFormed) :
    Equiv.Perm (Fin code.dartCount) where
  toFun := code.pairing
  invFun := code.pairing
  left_inv := hwellFormed.2.1
  right_inv := hwellFormed.2.1

@[simp]
theorem pairingPermutation_apply
    (code : MapCode) (hwellFormed : code.WellFormed)
    (dart : Fin code.dartCount) :
    code.pairingPermutation hwellFormed dart =
      code.pairing dart :=
  rfl

/-- The pairing permutation is an involution. -/
theorem pairingPermutation_mul_self
    (code : MapCode) (hwellFormed : code.WellFormed) :
    code.pairingPermutation hwellFormed *
        code.pairingPermutation hwellFormed =
      1 := by
  ext dart
  simp [Equiv.Perm.mul_apply,
    hwellFormed.2.1 dart]

/-- The pairing permutation has no fixed darts. -/
theorem pairingPermutation_ne
    (code : MapCode) (hwellFormed : code.WellFormed)
    (dart : Fin code.dartCount) :
    code.pairingPermutation hwellFormed dart ≠ dart :=
  hwellFormed.2.2 dart

/-- The face successor `rotation ∘ pairing` as a permutation. -/
noncomputable def facePermutation
    (code : MapCode) (hwellFormed : code.WellFormed) :
    Equiv.Perm (Fin code.dartCount) :=
  (code.pairingPermutation hwellFormed).trans
    (code.rotationPermutation hwellFormed)

@[simp]
theorem facePermutation_apply
    (code : MapCode) (hwellFormed : code.WellFormed)
    (dart : Fin code.dartCount) :
    code.facePermutation hwellFormed dart =
      code.faceRotation dart :=
  rfl

/-- The executable vertex count is the proof-side orbit count of the
rotation permutation. -/
theorem vertexCount_eq_orbitCount
    (code : MapCode) (hwellFormed : code.WellFormed) :
    code.vertexCount =
      Permutation.orbitCount
        (code.rotationPermutation hwellFormed) := by
  apply Permutation.countOrbits_eq_orbitCount
  intro dart
  rfl

/-- The executable face count is the proof-side orbit count of the face
permutation. -/
theorem faceCount_eq_orbitCount
    (code : MapCode) (hwellFormed : code.WellFormed) :
    code.faceCount =
      Permutation.orbitCount
        (code.facePermutation hwellFormed) := by
  apply Permutation.countOrbits_eq_orbitCount
  intro dart
  rfl

end Undec.Core.Holant.Source.MapCode
