module

public import Undec.Core.Holant.Problem.PlanarPottsRadialIndexedLeafPairs
public import Undec.Core.Holant.Source.PermutationFirstReturnEmbeddingPredecessor

/-!
# First returns at the radial tile's physical leaf darts

The leaf dart immediately precedes the boundary incoming-blue dart on
the same tile face. Shifting the proved boundary first-return section
therefore puts its marks at the actual corner-join targets.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source.Permutation

/-- The face permutation first returns to the rotation-fixed boundary
leaves in the four-side boundary order. -/
theorem radialTileArithmeticMapCode_boundaryLeaf_firstReturn
    (k : ℕ) (hk : 0 < k) :
    FirstReturnOnEmbedding
      ((radialTileArithmeticMapCode k hk).facePermutation
        (radialTileArithmeticMapCode_isPlane k hk).1)
      (radialBoundaryNext k)
      (radialLocalLeafDart k) := by
  let face := (radialTileArithmeticMapCode k hk).facePermutation
    (radialTileArithmeticMapCode_isPlane k hk).1
  let blue : RadialBoundaryPort k →
      Fin (radialTileArithmeticMapCode k hk).dartCount :=
    fun port => radialTileDartNumberEquiv k
      (.inl ((radialTileVertexLabelEquiv k hk).symm
        (radialBoundaryPortSlot hk port), 1))
  have hblueLabel (port : RadialBoundaryPort k) :
      (radialTileVertexLabelEquiv k hk).symm
        (radialBoundaryPortSlot hk port) = Sum.inl port := by
    apply (radialTileVertexLabelEquiv k hk).injective
    simp [radialTileVertexLabelEquiv, radialTileVertexLabelSlot]
  have hface (port : RadialBoundaryPort k) :
      face (radialLocalLeafDart k port) = blue port := by
    change (radialTileArithmeticMapCode k hk).rotation
        ((radialTileArithmeticMapCode k hk).pairing
          (radialTileDartNumberEquiv k (.inr port))) = blue port
    rw [radialTileArithmeticMapCode_pairing_encode,
      radialTileArithmeticMapCode_rotation_encode]
    simp [radialTileDartMate, radialTileRotation,
      radialTileLocalRotate, radialTileRedSide,
      blue, hblueLabel]
    rfl
  have hreturn : FirstReturnOnEmbedding face
      (radialBoundaryNext k) blue :=
    radialTileArithmeticMapCode_boundaryPort_firstReturn k hk
  have hshift := hreturn.predecessor face (radialBoundaryNext k) blue
  have hsection : (fun port => face.symm (blue port)) =
      radialLocalLeafDart k := by
    funext port
    apply face.injective
    rw [face.apply_symm_apply]
    exact (hface port).symm
  rw [hsection] at hshift
  exact hshift

end Undec.Core.Holant.Problem
