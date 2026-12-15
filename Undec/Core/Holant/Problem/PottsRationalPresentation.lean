module

public import Undec.Core.Holant.Problem.PottsBipartiteEqualityChain

/-!
# A fixed exact presentation of the three-state Potts palette

The zero-temperature parameter and all equality tables are rational.
This concrete presentation places the fixed bipartite palette directly
in the challenge's exact-number-field problem type.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Statement

/-- The fixed three-state rational palette with unary/trivalent left
equality and interaction/identity right signatures. -/
noncomputable def rationalPottsPresentation : Presentation 3 where
  K := ℚ
  field := inferInstance
  algebra := inferInstance
  dimension := 1
  coordinates := (LinearEquiv.piUnique ℚ (fun _ : Fin 1 => ℚ)).symm
  intoQbar := algebraMap ℚ Qbar
  palette := fixedPalette (-1 : ℚ)

@[simp] theorem rationalPottsPresentation_palette :
    rationalPottsPresentation.palette =
      fixedPalette (-1 : ℚ) := rfl

@[simp] theorem rationalPottsPresentation_coordinate
    (value : ℚ) :
    rationalPottsPresentation.coordinates value (0 : Fin 1) = value := rfl

/-- Base change preserves this fixed finite palette, including the
identity strand and the temperature parameter. -/
theorem fixedPalette_map
    {K L : Type} [CommSemiring K] [CommSemiring L]
    (f : K →+* L) (weight : K) :
    (fixedPalette weight).map f = fixedPalette (f weight) := by
  simp [fixedPalette, Palette.map, Signature.map,
    equalitySignature, interactionSignature]
  funext colours
  split_ifs <;> simp_all

@[simp] theorem rationalPottsPresentation_denotation :
    rationalPottsPresentation.denotation =
      fixedPalette (-1 : Qbar) := by
  change (fixedPalette (-1 : ℚ)).map (algebraMap ℚ Qbar) =
    fixedPalette (-1 : Qbar)
  rw [fixedPalette_map]
  simp

end Undec.Core.Holant.Problem.Potts
