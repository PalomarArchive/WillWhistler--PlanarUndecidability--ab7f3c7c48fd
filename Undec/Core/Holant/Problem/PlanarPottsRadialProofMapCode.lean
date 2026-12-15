module

public import Undec.Core.Holant.Problem.PlanarPottsRadialTypedFaceSteps

/-!
# Proof-side numeric code of the full radial tile

Transporting the typed pairing and rotation through an arbitrary
finite numbering gives a well-formed `MapCode` with the expected
dart count and exact face step. This uses `Fintype.equivFin` and is
not the polynomial-time public-code writer. Its planarity and
outer-face order remain separate theorems.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

noncomputable def radialTileDartEquivFin (k : ℕ) :
    RadialTileDart k ≃ Fin (Fintype.card (RadialTileDart k)) :=
  Fintype.equivFin (RadialTileDart k)

/-- Numeric form of the typed full-tile map. The numbering is chosen
only for proof-side existence. -/
noncomputable def radialTileProofMapCode (k : ℕ) (hk : 0 < k) :
    MapCode where
  dartCount := Fintype.card (RadialTileDart k)
  rotation := fun dart =>
    radialTileDartEquivFin k
      (radialTileRotation k ((radialTileDartEquivFin k).symm dart))
  pairing := fun dart =>
    radialTileDartEquivFin k
      (radialTilePairing k hk ((radialTileDartEquivFin k).symm dart))

theorem radialTileProofMapCode_rotation_encode
    (k : ℕ) (hk : 0 < k) (dart : RadialTileDart k) :
    (radialTileProofMapCode k hk).rotation
      (radialTileDartEquivFin k dart) =
      radialTileDartEquivFin k (radialTileRotation k dart) := by
  simp [radialTileProofMapCode]

theorem radialTileProofMapCode_pairing_encode
    (k : ℕ) (hk : 0 < k) (dart : RadialTileDart k) :
    (radialTileProofMapCode k hk).pairing
      (radialTileDartEquivFin k dart) =
      radialTileDartEquivFin k (radialTilePairing k hk dart) := by
  simp [radialTileProofMapCode]

theorem radialTileProofMapCode_wellFormed
    (k : ℕ) (hk : 0 < k) :
    (radialTileProofMapCode k hk).WellFormed := by
  constructor
  · exact (radialTileDartEquivFin k).bijective.comp
      ((radialTileRotation k).bijective.comp
        (radialTileDartEquivFin k).symm.bijective)
  constructor
  · intro dart
    obtain ⟨typed, rfl⟩ :=
      (radialTileDartEquivFin k).surjective dart
    rw [radialTileProofMapCode_pairing_encode,
      radialTileProofMapCode_pairing_encode]
    exact congrArg (radialTileDartEquivFin k)
      (radialTileDartMate_involutive k hk typed)
  · intro dart hfixed
    obtain ⟨typed, rfl⟩ :=
      (radialTileDartEquivFin k).surjective dart
    rw [radialTileProofMapCode_pairing_encode] at hfixed
    exact radialTileDartMate_ne k hk typed
      ((radialTileDartEquivFin k).injective hfixed)

theorem radialTileProofMapCode_dartCount
    (k : ℕ) (hk : 0 < k) :
    (radialTileProofMapCode k hk).dartCount =
      12 * k * k + 4 * k :=
  radialTileDart_card k hk

theorem radialTileProofMapCode_face_encode
    (k : ℕ) (hk : 0 < k) (dart : RadialTileDart k) :
    (radialTileProofMapCode k hk).faceRotation
      (radialTileDartEquivFin k dart) =
      radialTileDartEquivFin k
        (radialTileFacePermutation k hk dart) := by
  simp only [MapCode.faceRotation,
    radialTileProofMapCode_pairing_encode,
    radialTileProofMapCode_rotation_encode]
  rfl

end Undec.Core.Holant.Problem
