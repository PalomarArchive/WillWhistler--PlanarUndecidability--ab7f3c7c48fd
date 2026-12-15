module

public import Undec.Core.Holant.Problem.PlanarPottsRadialRedEdgeSites
public import Undec.Core.Holant.Problem.PlanarPottsSeriesSelectedUntouched

/-!
# Blue edges in the red-subdivided radial map

The radial red-site schedule avoids both darts of every blue edge.
The selected series operation therefore retains each blue pairing
and every original vertex rotation.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

/-- Original rotation is literal on the red-subdivided radial map. -/
theorem radialSourceJoinedRedSubdivision_rotation_old
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (hplane : (radialSourceJoinedMap code hwell k hk).IsPlane)
    (extra : ℕ)
    (dart : Fin (radialSourceJoinedMap code hwell k hk).dartCount) :
    let state := radialSourceJoinedRedSubdivisionState
      code hwell k hk hplane extra
    state.input.val.rotation (state.oldDart dart) =
      state.oldDart
        ((radialSourceJoinedMap code hwell k hk).rotation dart) := by
  change (radialSourceJoinedRedSubdivisionState
      code hwell k hk hplane extra).input.val.rotation
      ((radialSourceJoinedRedSubdivisionState
        code hwell k hk hplane extra).oldDart dart) =
      (radialSourceJoinedRedSubdivisionState
        code hwell k hk hplane extra).oldDart
          ((radialSourceJoinedMap code hwell k hk).rotation dart)
  exact OriginalSeriesState.run_rotation_old
    (OriginalSeriesState.initial
      (⟨radialSourceJoinedMap code hwell k hk,
        hplane⟩ : PlanarPottsInput))
    dart ((radialSourceJoinedMap code hwell k hk).rotation dart)
    (radialSourceJoinedRedSubdivisionSites code hwell k hk extra) rfl

/-- Every blue edge of the compact radial map is still an edge of
the red-subdivided map, with its original dart labels retained. -/
theorem radialSourceJoinedRedSubdivision_pairing_blue
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (hplane : (radialSourceJoinedMap code hwell k hk).IsPlane)
    (extra : ℕ)
    (blue : Fin (radialSourceJoinedMap code hwell k hk).dartCount)
    (hblue : radialSourceJoinedDartIsRed code hwell k hk blue = false) :
    let state := radialSourceJoinedRedSubdivisionState
      code hwell k hk hplane extra
    state.input.val.pairing (state.oldDart blue) =
      state.oldDart
        ((radialSourceJoinedMap code hwell k hk).pairing blue) := by
  change (radialSourceJoinedRedSubdivisionState
      code hwell k hk hplane extra).input.val.pairing
      ((radialSourceJoinedRedSubdivisionState
        code hwell k hk hplane extra).oldDart blue) =
      (radialSourceJoinedRedSubdivisionState
        code hwell k hk hplane extra).oldDart
          ((radialSourceJoinedMap code hwell k hk).pairing blue)
  apply seriesSubdivideSelected_pairing_of_untouched
    (⟨radialSourceJoinedMap code hwell k hk,
      hplane⟩ : PlanarPottsInput)
    blue (radialSourceJoinedRedSubdivisionSites
      code hwell k hk extra)
  intro site hsite
  exact radialSourceJoinedRedSubdivisionSites_avoid_blue
    code hwell k hk extra blue hblue site hsite

end Undec.Core.Holant.Problem
