module

public import Undec.Core.Holant.Problem.PlanarPottsDartExpansionGeometry
public import Undec.Core.Holant.Problem.PlanarPottsDartExpansionSemantics
public import Undec.Core.Holant.Problem.PottsRationalPresentation
public import Undec.Core.Holant.Statement.CoefficientChange

/-!
# The fixed rational target of the direct Potts expansion

The map is independent of the source input's degree sequence: every left
row uses trivalent equality and every right row uses one of two binary
signatures. Its exact Holant value is the source proper-colouring count.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Statement

/-- A source plane map produces a valid plane instance of the single fixed
rational three-state palette. -/
noncomputable def dartExpansionPlaneInput
    (input : PlanarPottsInput) :
    PlaneInput rationalPottsPresentation :=
  ⟨dartExpansionCode input,
    ⟨by
      change (dartExpansionCode input).WellFormed
        (fixedPalette (-1 : ℚ))
      exact dartExpansionCode_wellFormed (-1 : ℚ) input,
      dartExpansionCode_isPlane input⟩⟩

@[simp] theorem dartExpansionPlaneInput_code
    (input : PlanarPottsInput) :
    (dartExpansionPlaneInput input).val = dartExpansionCode input := rfl

/-- The target oracle answer is exactly the number of proper three-colourings,
with no scaling or interpolation. -/
theorem holant_dartExpansion_rational
    (input : PlanarPottsInput) :
    holant rationalPottsPresentation.palette
        (dartExpansionPlaneInput input).val =
      (planarThreeColouringCount input : ℚ) := by
  change holant (fixedPalette (-1 : ℚ))
      (dartExpansionCode input) =
    (planarThreeColouringCount input : ℚ)
  calc
    holant (fixedPalette (-1 : ℚ))
        (dartExpansionCode input) =
      holant ((fixedPalette (-1 : ℤ)).map
        (Int.castRingHom ℚ)) (dartExpansionCode input) := by
          rw [fixedPalette_map]
          norm_num
    _ = (Int.castRingHom ℚ)
        (holant (fixedPalette (-1 : ℤ))
          (dartExpansionCode input)) := by
          exact holant_map (Int.castRingHom ℚ)
            (fixedPalette (-1 : ℤ)) (dartExpansionCode input)
    _ = (planarThreeColouringCount input : ℚ) := by
      rw [holant_dartExpansion_neg_one]
      norm_num

end Undec.Core.Holant.Problem.Potts
