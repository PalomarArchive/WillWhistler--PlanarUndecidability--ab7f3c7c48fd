module

public import Undec.Core.Holant.Bridge.PottsE5CanonicalEncodedReduction
public import Undec.Core.Holant.Bridge.PottsE5NaturalAnswerComposition
public import Undec.Core.Holant.Bridge.PottsPositivePointConditionalHardness
public import Undec.Core.Holant.Bridge.PottsDiagonalCurveComplete

/-!
# Conditional planar colouring completeness from the radial equation

The proved diagonal-curve sharp-counting source composes with the
canonical E5 chromatic reduction. The only mathematical premise is the
named radial coefficient equation. The fixed positive Potts palette
then inherits hardness through the already checked weight-one bridge.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Reduction.Exact

/-- For each fixed `q ≥ 4`, the exact radial coefficient identity
implies public finite-query sharp-counting completeness of planar
proper `q`-colouring. -/
theorem planarQColouringsSharpPComplete_of_radialE5
    (q : ℕ) (hq : 4 ≤ q) (presentation : Presentation q)
    (hRadial : RadialE5CoefficientEquation q) :
    PlanarQColouringsSharpPComplete q := by
  intro problem
  obtain ⟨initial⟩ :=
    planarRationalDiagonalCurveSharpPComplete problem
  exact ⟨diagonalToColour_comp q initial
    (radialE5CanonicalDiagonalEncodedFiniteQuery
      q hq presentation hRadial)⟩

/-- The fixed actual `I_q+J_q` palette is sharp-counting hard once the
radial coefficient identity is proved for this colour count. -/
theorem qFixedPositivePotts_isSharpPHard_of_radialE5
    {q : ℕ} (hq : 4 ≤ q) (P : Presentation q)
    (hpalette : P.palette = Potts.qFixedPalette q (1 : P.K))
    (hRadial : RadialE5CoefficientEquation q) :
    IsSharpPHard P :=
  qFixedPositivePotts_isSharpPHard_of_qColouringSource
    P hpalette
    (planarQColouringsSharpPComplete_of_radialE5
      q hq P hRadial)

end Undec.Core.Holant.Bridge
