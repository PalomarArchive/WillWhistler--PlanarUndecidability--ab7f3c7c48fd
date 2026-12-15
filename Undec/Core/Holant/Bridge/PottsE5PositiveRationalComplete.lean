module

public import Undec.Core.Holant.Bridge.PottsE5OfficialDegreeHandoff
public import Undec.Core.Holant.Problem.PlanarPottsRadialE5OfficialOldDegree

/-!
# Fixed positive planar Potts hardness

The physical radial selection has degree two at old and appended
vertices. Its exact selected-component count equals the source port
count. These geometric facts close the coefficient equation and the
costed planar reduction for the fixed positive point.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

theorem radialE5OfficialUniformDegree :
    RadialE5OfficialUniformDegree :=
  radialE5OfficialUniformDegree_of_old
    (fun source k hk verticalTiles old =>
      radialE5Old_selectedHalfEdgeDegree_two
        source k hk verticalTiles old)

theorem radialE5TotalComponentGeometry :
    RadialE5TotalComponentGeometry :=
  radialE5TotalComponentGeometry_of_officialUniformDegree
    radialE5OfficialUniformDegree

end Undec.Core.Holant.Problem

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Statement

/-- The official planar q-colouring source is sharp-counting
complete for every q at least four. -/
theorem planarQColouringsSharpPComplete
    (q : ℕ) (hq : 4 ≤ q) :
    PlanarQColouringsSharpPComplete q :=
  planarQColouringsSharpPComplete_of_totalComponentGeometry
    q hq (Potts.qPositiveRationalPresentation q)
    radialE5TotalComponentGeometry

/-- The fixed rational weight-one q-state planar Potts palette is
sharp-counting hard for every q at least four. -/
theorem qPositiveRationalPotts_isSharpPHard
    (q : ℕ) (hq : 4 ≤ q) :
    IsSharpPHard (Potts.qPositiveRationalPresentation q) :=
  qPositiveRationalPotts_isSharpPHard_of_officialUniformDegree
    q hq radialE5OfficialUniformDegree

/-- The same fixed positive point is hard in any supplied exact
presentation whose palette is the weight-one q-state Potts palette. -/
theorem qFixedPositivePotts_isSharpPHard
    {q : ℕ} (hq : 4 ≤ q) (P : Presentation q)
    (hpalette : P.palette = Potts.qFixedPalette q (1 : P.K)) :
    IsSharpPHard P :=
  qFixedPositivePotts_isSharpPHard_of_totalComponentGeometry
    hq P hpalette radialE5TotalComponentGeometry

end Undec.Core.Holant.Bridge
