module

public import Undec.Core.Holant.Bridge.PottsDiagonalCurveHardness
public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntSharpAnchor

/-!
# Complete sharp-counting source for rational diagonal-curve coefficients

The checked planar three-colouring source theorem discharges the named
anchor hypothesis of the public coefficient-oracle reduction.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Reduction.Exact

/-- Every counting problem has a public encoded finite-query reduction
to the full rational diagonal-curve coefficient oracle. -/
theorem planarRationalDiagonalCurveSharpPComplete :
    ∀ problem : CountingProblem,
      Nonempty (EncodedFiniteQuery encodeBits encodeNat
        encodePlanarPottsInput (encodeList encodeRat)
        problem.count planarRationalDiagonalCurveCoefficients) :=
  planarRationalDiagonalCurveSharpPComplete_of_anchor
    planarThreeColouringsSharpPComplete

end Undec.Core.Holant.Problem
