module

public import Undec.Core.Holant.Problem.PlanarPottsRadialBoundaryFaceFirstReturn

/-!
# Boundary first return in the numbered radial tile

Transport of the typed full-face first return along the proof-side dart
numbering gives the same oriented boundary-port cycle in the numeric
plane map.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem
open Undec.Core.Holant.Source.Permutation

/-- The numeric proof-side face permutation first returns to
boundary ports in their oriented cyclic order. -/
theorem radialTileProofMapCode_boundaryPort_firstReturn
    (k : ℕ) (hk : 0 < k) :
    FirstReturnOnEmbedding
      ((radialTileProofMapCode k hk).facePermutation
        (radialTileProofMapCode_wellFormed k hk))
      (radialBoundaryNext k)
      (fun port : RadialBoundaryPort k =>
        radialTileDartEquivFin k
          (.inl
            ((radialTileVertexLabelEquiv k hk).symm
              (radialBoundaryPortSlot hk port), 1))) := by
  let e := radialTileDartEquivFin k
  have hconj (dart : RadialTileDart k) :
      ((radialTileProofMapCode k hk).facePermutation
        (radialTileProofMapCode_wellFormed k hk)) (e dart) =
      e (radialTileFacePermutation k hk dart) := by
    exact radialTileProofMapCode_face_encode k hk dart
  have h := FirstReturnOnEmbedding.transportAmbient
    (radialTileFacePermutation k hk)
    ((radialTileProofMapCode k hk).facePermutation
      (radialTileProofMapCode_wellFormed k hk))
    (radialBoundaryNext k)
    (fun port : RadialBoundaryPort k =>
      (Sum.inl
        ((radialTileVertexLabelEquiv k hk).symm
          (radialBoundaryPortSlot hk port), 1) :
          RadialTileDart k))
    e hconj
    (radialTileFace_boundaryPort_firstReturn k hk)
  exact h

end Undec.Core.Holant.Problem
