module

public import Undec.Core.Holant.Problem.PlanarPottsRadialInOuterOrbitCount
public import Undec.Core.Holant.Problem.PlanarPottsRadialTypedBlueReturn
public import Undec.Core.Holant.Problem.PlanarPottsRadialBoundarySlots
public import Undec.Core.Holant.Problem.PlanarPottsRadialProofMapCode

/-!
# Boundary leaves of the radial tile

Every boundary port lies outside the interior incoming-return chart.
The single complementary incoming-return orbit therefore places all
boundary leaf darts on one face of the full tile.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source.Permutation
open scoped Classical

/-- A boundary port's blue slot is outside the interior incoming-return chart. -/
theorem radialBoundaryPortSlot_not_inner
    (k : ℕ) (hk : 0 < k) (port : RadialBoundaryPort k) :
    ¬radialTileInInner k hk (radialBoundaryPortSlot hk port) := by
  rcases port with ⟨side, index⟩
  fin_cases side
  all_goals
    rintro ⟨⟨⟨a,b⟩,phase⟩, hslot⟩
  all_goals
    fin_cases phase <;>
      simp [radialTileInInnerSlot, radialBoundaryPortSlot] at hslot <;>
      omega

/-- All boundary leaf darts lie on the same full-tile face. -/
theorem radialTileFace_boundaryLeaves_sameCycle
    (k : ℕ) (hk : 0 < k)
    (first second : RadialBoundaryPort k) :
    (radialTileFacePermutation k hk).SameCycle
      (.inr first) (.inr second) := by
  let e := radialTileVertexLabelEquiv k hk
  have hinter (label : RadialTileVertexLabel k) :
      e (radialTileInBlueReturn k hk label) =
        radialTileInBlueReturnSlot k hk (e label) := by
    simp [e, radialTileInBlueReturnSlot]
  have hreturn :
      (radialTileInBlueReturn k hk).SameCycle
        (.inl first) (.inl second) := by
    apply (sameCycle_congr e hinter _ _).mpr
    change (radialTileInBlueReturnSlot k hk).SameCycle
      (radialBoundaryPortSlot hk first)
      (radialBoundaryPortSlot hk second)
    exact (radialTileInOuter_reachable k hk _
      (radialBoundaryPortSlot_not_inner k hk first)).symm.trans
      (radialTileInOuter_reachable k hk _
        (radialBoundaryPortSlot_not_inner k hk second))
  have hblue :=
    (radialTileFace_blueIn_sameCycle_iff_return k hk
      (.inl first) (.inl second)).mpr hreturn
  have hfirst := radialTileFace_sameCycle_next k hk (.inr first)
  have hsecond := radialTileFace_sameCycle_next k hk (.inr second)
  rw [radialTileFace_leaf] at hfirst hsecond
  exact hfirst.trans (hblue.trans hsecond.symm)

/-- The numbered proof-side plane map places every pair of boundary
leaf darts on one face. -/
theorem radialTileProofMapCode_boundaryLeaves_sameCycle
    (k : ℕ) (hk : 0 < k)
    (first second : RadialBoundaryPort k) :
    ((radialTileProofMapCode k hk).facePermutation
      (radialTileProofMapCode_wellFormed k hk)).SameCycle
      (radialTileDartEquivFin k (.inr first))
      (radialTileDartEquivFin k (.inr second)) := by
  let e := radialTileDartEquivFin k
  have hintertwines (dart : RadialTileDart k) :
      e (radialTileFacePermutation k hk dart) =
        ((radialTileProofMapCode k hk).facePermutation
          (radialTileProofMapCode_wellFormed k hk)) (e dart) := by
    exact (radialTileProofMapCode_face_encode k hk dart).symm
  exact (sameCycle_congr e hintertwines _ _).mp
    (radialTileFace_boundaryLeaves_sameCycle k hk first second)

end Undec.Core.Holant.Problem
