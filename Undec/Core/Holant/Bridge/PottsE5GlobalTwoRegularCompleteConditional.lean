module

public import Undec.Core.Holant.Bridge.PottsE5ColouringCompleteConditional
public import Undec.Core.Holant.Problem.PlanarPottsRadialE5GlobalTwoRegularFlowBridge

/-!
# Fixed-point E5 hardness from global selected degree two

The only remaining geometric premise concerns the official selected
edge sets of the public radial queries.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem

theorem planarQColouringsSharpPComplete_of_globalTwoRegularGeometry
    (q : ℕ) (hq : 4 ≤ q) (presentation : Presentation q)
    (hgeometry : RadialE5GlobalTwoRegularGeometry) :
    PlanarQColouringsSharpPComplete q :=
  planarQColouringsSharpPComplete_of_radialE5 q hq presentation
    (radialE5CoefficientEquation_of_globalTwoRegularGeometry q hgeometry)

theorem qFixedPositivePotts_isSharpPHard_of_globalTwoRegularGeometry
    {q : ℕ} (hq : 4 ≤ q) (P : Presentation q)
    (hpalette : P.palette = Potts.qFixedPalette q (1 : P.K))
    (hgeometry : RadialE5GlobalTwoRegularGeometry) :
    IsSharpPHard P :=
  qFixedPositivePotts_isSharpPHard_of_radialE5 hq P hpalette
    (radialE5CoefficientEquation_of_globalTwoRegularGeometry q hgeometry)

end Undec.Core.Holant.Bridge
