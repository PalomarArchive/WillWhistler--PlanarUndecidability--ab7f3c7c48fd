module

public import Undec.Core.Holant.Problem.PottsMedialOfficialQuery
public import Undec.Core.Holant.Bridge.PaletteLabelTableSemantics

/-!
# A concrete direct medial palette

The two signatures needed by the direct physical medial compiler are
one reversed four-bundle site tensor on the left and binary equality
on the right. Fixing them as a two-entry palette makes the resource
hypothesis explicit before any gadget substitution into another
palette.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PottsMedial

open Undec.Core.Holant.Statement

/-- One actual four-bundle site signature and one actual equality turn. -/
noncomputable def fixedMedialPalette
    (K : Type) [Field K] (d u : ℕ) : Palette K d where
  left := [{ arity := 4 * u
             table := pottsReversedSiteTensor (K := K) d u }]
  right := [{ arity := 2
              table := fun assignment =>
                if assignment 0 = assignment 1
                  then 1 else 0 }]

/-- The same exact number field and output coordinates, equipped with
the direct medial palette. -/
noncomputable def fixedMedialPresentation
    {d : ℕ} (P : Presentation d) (u : ℕ) :
    Presentation d :=
  P.withPalette (fixedMedialPalette P.K d u)

/-- The concrete two-signature presentation satisfies the exact
physical resource equations at every positive width. -/
noncomputable def fixedMedialResources
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (hu : 0 < u) :
    DirectPaletteResources
      (fixedMedialPresentation P u) u where
  positiveWidth := hu
  siteLabel := ⟨0, by simp [fixedMedialPresentation,
    fixedMedialPalette, Presentation.withPalette]⟩
  turnLabel := ⟨0, by simp [fixedMedialPresentation,
    fixedMedialPalette, Presentation.withPalette]⟩
  siteArity := by
    simp [fixedMedialPresentation, fixedMedialPalette,
      Presentation.withPalette]
  turnArity := by
    simp [fixedMedialPresentation, fixedMedialPalette,
      Presentation.withPalette]
  siteTable := by
    intro assignment
    rfl
  turnTable := by
    intro assignment
    rfl

end Undec.Core.Holant.Problem.PottsMedial
