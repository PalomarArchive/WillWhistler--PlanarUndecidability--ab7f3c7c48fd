module

public import Undec.Core.Holant.Problem.PlanarPottsRadialTypedRotation

/-!
# Local face steps in the full radial tile

These equations expose the face permutation without requiring a
global orbit theorem. They are the exact local rules checked by the
direct numbered-map prototype.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

theorem radialTileFace_leaf (k : ℕ) (hk : 0 < k)
    (port : RadialBoundaryPort k) :
    radialTileFacePermutation k hk (.inr port) =
      .inl (.inl port, 1) := by
  change radialTileRotation k
    (radialTileDartMate k hk (.inr port)) = _
  simp [
    radialTileDartMate, radialTileRotation,
    radialTileLocalRotate, radialTileRedSide]

theorem radialTileFace_boundaryRed (k : ℕ) (hk : 0 < k)
    (port : RadialBoundaryPort k) :
    radialTileFacePermutation k hk (.inl (.inl port, 2)) =
      .inr port := by
  change radialTileRotation k
    (radialTileDartMate k hk (.inl (.inl port, 2))) = _
  simp [
    radialTileDartMate, radialTileRotation]

theorem radialTileFace_blueOut (k : ℕ) (hk : 0 < k)
    (label : RadialTileVertexLabel k) :
    radialTileFacePermutation k hk (.inl (label, 0)) =
      .inl (radialTileBlueNextLabel k hk label,
        radialTileLocalRotate
          (radialTileRedSide
            (radialTileBlueNextLabel k hk label)) 1) := by
  change radialTileRotation k
    (radialTileDartMate k hk (.inl (label, 0))) = _
  simp [
    radialTileDartMate, radialTileRotation]

theorem radialTileFace_blueIn (k : ℕ) (hk : 0 < k)
    (label : RadialTileVertexLabel k) :
    radialTileFacePermutation k hk (.inl (label, 1)) =
      .inl ((radialTileBlueNextLabel k hk).symm label,
        radialTileLocalRotate
          (radialTileRedSide
            ((radialTileBlueNextLabel k hk).symm label)) 0) := by
  change radialTileRotation k
    (radialTileDartMate k hk (.inl (label, 1))) = _
  simp [
    radialTileDartMate, radialTileRotation]

theorem radialTileFace_redNortheast (k : ℕ) (hk : 0 < k)
    (site : RadialRedSite k) :
    radialTileFacePermutation k hk
      (.inl (.inr (site, false), 2)) =
      .inl (.inr (site, true),
        radialTileLocalRotate
          (radialTileRedSide (.inr (site, true))) 2) := by
  change radialTileRotation k
    (radialTileDartMate k hk (.inl (.inr (site, false), 2))) = _
  simp [
    radialTileDartMate, radialTileRotation]

theorem radialTileFace_redSouthwest (k : ℕ) (hk : 0 < k)
    (site : RadialRedSite k) :
    radialTileFacePermutation k hk
      (.inl (.inr (site, true), 2)) =
      .inl (.inr (site, false),
        radialTileLocalRotate
          (radialTileRedSide (.inr (site, false))) 2) := by
  change radialTileRotation k
    (radialTileDartMate k hk (.inl (.inr (site, true), 2))) = _
  simp [
    radialTileDartMate, radialTileRotation]

end Undec.Core.Holant.Problem
