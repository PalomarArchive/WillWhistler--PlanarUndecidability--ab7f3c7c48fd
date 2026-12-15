module

public import Undec.Core.Holant.Bridge.PottsDiagonalCurvePublicRecovery
public import Undec.Core.Holant.Bridge.EncodedStructuredComposition
public import Undec.Core.Holant.Bridge.EncodedReduction

/-!
# Sharp counting hardness of the full diagonal-curve coefficient oracle

The proved planar three-colouring anchor composes with the single public
series-stretch query. The target oracle returns the complete signed
coefficient row, embedded in the rational field and encoded as a nested
public list.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Reduction.Exact

/-- Every finite-query source for planar three-colouring reduces to the
full rational diagonal-curve coefficient oracle with standard public
TM2 query and recovery machines. -/
noncomputable def planarRationalDiagonalCurveCompose
    {source : List Bool → ℕ}
    (initial : PlanarPottsFiniteQuery source) :
    EncodedFiniteQuery encodeBits encodeNat
      encodePlanarPottsInput (encodeList encodeRat)
      source planarRationalDiagonalCurveCoefficients :=
  EncodedFiniteQuery.comp
    initial.toEncodedFiniteQuery
    planarColourToRationalDiagonalCurveEncodedFiniteQuery
    encodeBits_injective
    encodePlanarPottsInput_injective
    encodePlanarPottsInput_injective
    encodeNat_injective
    encodeNat_injective
    encodeRatList_injective
    encodeNatList_injective
    encodeRatListList_injective
    wrapped_encodePlanarPottsInput
    wrapped_encodePlanarPottsInput
    wrapped_encodeRatRow
    (by
      intro input symbol hsymbol
      obtain ⟨bit, _, rfl⟩ := List.mem_map.mp hsymbol
      cases bit <;> decide)

/-- The full diagonal-curve coefficient oracle inherits sharp-counting
hardness from the named planar three-colouring source. -/
theorem planarRationalDiagonalCurveSharpPComplete_of_anchor
    (hanchor : PlanarThreeColouringsSharpPComplete) :
    ∀ problem : CountingProblem,
      Nonempty (EncodedFiniteQuery encodeBits encodeNat
        encodePlanarPottsInput (encodeList encodeRat)
        problem.count planarRationalDiagonalCurveCoefficients) := by
  intro problem
  obtain ⟨initial⟩ := hanchor problem
  exact ⟨planarRationalDiagonalCurveCompose initial⟩

end Undec.Core.Holant.Problem
