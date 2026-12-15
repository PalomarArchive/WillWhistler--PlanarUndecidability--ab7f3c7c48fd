module

public import Undec.Core.Holant.Problem.PlanarPottsPendantMapConnected
public import Undec.Core.Holant.Problem.PlanarPottsAnchor
public import Mathlib.Tactic

/-!
# Certified plane-map pendant insertion

The numbered insertion preserves well-formedness, connectedness, and
Euler characteristic, and it adds two darts. It therefore maps every
official connected plane-map input with a chosen dart to another
official input. Proper three-colouring counts double exactly.

The output is given by explicit finite rotation and pairing tables;
the polynomial-time TM2 printer for its public word is a separate
machine-level construction.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Statement

/-- A certified connected plane input with one new pendant edge at the
vertex incident to `site`. -/
def pendantPlanarPottsInput (input : PlanarPottsInput)
    (site : Fin input.val.dartCount) : PlanarPottsInput :=
  ⟨pendantMapCode input.val site, by
    obtain ⟨hwell, hnonempty, hconnected, heuler⟩ := input.property
    exact ⟨pendantMapCode_wellFormed input.val hwell site,
      by simp,
      pendantMapCode_connected input.val hwell hconnected site,
      by rw [pendantMapCode_eulerCharacteristic input.val hwell site]; exact heuler⟩⟩

@[simp]
theorem pendantPlanarPottsInput_dartCount
    (input : PlanarPottsInput) (site : Fin input.val.dartCount) :
    (pendantPlanarPottsInput input site).val.dartCount =
      input.val.dartCount + 2 := rfl

/-- The actual named planar source value doubles under a certified
pendant insertion, including the zero-colouring case. -/
theorem planarThreeColouringCount_pendant
    (input : PlanarPottsInput) (site : Fin input.val.dartCount) :
    planarThreeColouringCount (pendantPlanarPottsInput input site) =
      2 * planarThreeColouringCount input := by
  classical
  unfold planarThreeColouringCount
  convert card_properThreeColourings_pendant
    input.val input.property.1 site using 1
  · apply Finset.sum_congr rfl
    intro colour _
    by_cases h : ProperThreeColouring
        (pendantMapCode input.val site) colour <;>
      simp [pendantPlanarPottsInput, h]

/-- The full official public word for this particular map operation is
the public encoder applied to the explicit enlarged table. -/
theorem encodePlanarPottsInput_pendant
    (input : PlanarPottsInput) (site : Fin input.val.dartCount) :
    encodePlanarPottsInput (pendantPlanarPottsInput input site) =
      encodePair encodeNat (encodeList encodeNat)
        (input.val.dartCount + 2,
          List.ofFn (fun dart : Fin (input.val.dartCount + 2) =>
            (pendantRotation input.val site dart).val) ++
          List.ofFn (fun dart : Fin (input.val.dartCount + 2) =>
            (appendedPairing input.val dart).val)) := by
  rfl

end Undec.Core.Holant.Problem
