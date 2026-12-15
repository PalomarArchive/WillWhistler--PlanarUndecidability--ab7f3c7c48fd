module

public import Undec.Core.Holant.Problem.PlanarThreeColouringOneInThreeOpenSemantics
public import Undec.Core.Holant.Problem.PlanarPottsOpenShapeVertexColours

/-!
# Exhaustiveness of the open clause colouring parameters

The earlier open-cell equation evaluates colourings built from eleven
vertex colours and three independent boundary colours. This module proves
that every proper flag colouring of the physical 40-flag cell has exactly
one such presentation. It removes a possible hidden counting multiplier.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Diagram

/-- Every internal vertex of the physical open clause has an actual port. -/
theorem oneInThreeClauseOpenShape_allVerticesOccupied :
    ∀ vertex : Fin oneInThreeClauseOpenShape.vertexCount,
      Nonempty (Fin (oneInThreeClauseOpenShape.arity vertex)) := by
  intro vertex
  fin_cases vertex <;> exact ⟨⟨0, by decide⟩⟩

/-- Read the unique vertex colours and the three independent boundary
colours from a flag-colouring table. -/
noncomputable def oneInThreeClauseOpenExtract
    (colour : Fin 40 → Fin 3) :
    (Fin 11 → Fin 3) × (Fin 3 → Fin 3) :=
  (openShapeVertexColour oneInThreeClauseOpenShape
      oneInThreeClauseOpenShape_allVerticesOccupied colour,
    fun boundary =>
      colour (oneInThreeClauseOpenShape.boundaryFlag boundary))

/-- Reconstruct every proper physical flag colouring exactly from its
vertex and independent boundary colours. -/
theorem oneInThreeClauseOpenFlagColour_extract
    (colour : Fin 40 → Fin 3)
    (hproper : OpenShapeProperThreeColouring
      oneInThreeClauseOpenShape colour) :
    oneInThreeClauseOpenFlagColour
        (oneInThreeClauseOpenExtract colour).1
        (oneInThreeClauseOpenExtract colour).2 = colour := by
  funext flag
  exact (openShapeProperThreeColouring_flag_eq_attachmentColour
    oneInThreeClauseOpenShape
    oneInThreeClauseOpenShape_wellFormed
    oneInThreeClauseOpenShape_allVerticesOccupied
    colour hproper flag).symm

/-- Extracting after constructing returns both input colour tables,
including all three separate boundary positions. -/
theorem oneInThreeClauseOpenExtract_flagColour
    (vertexColour : Fin 11 → Fin 3)
    (boundaryColour : Fin 3 → Fin 3) :
    oneInThreeClauseOpenExtract
      (oneInThreeClauseOpenFlagColour
        vertexColour boundaryColour) =
      (vertexColour, boundaryColour) := by
  apply Prod.ext
  · exact openShapeVertexColour_attachmentColour_eq
      oneInThreeClauseOpenShape
      oneInThreeClauseOpenShape_wellFormed
      oneInThreeClauseOpenShape_allVerticesOccupied
      vertexColour boundaryColour
  · exact openShapeBoundaryColour_attachmentColour_eq
      oneInThreeClauseOpenShape
      oneInThreeClauseOpenShape_wellFormed
      vertexColour boundaryColour

/-- The entire set of physical proper open-cell flag colourings is in
bijection with exactly the stated vertex/port edge constraints. -/
noncomputable def oneInThreeClauseOpenColouringEquiv :
    {colour : Fin 40 → Fin 3 //
      OpenShapeProperThreeColouring oneInThreeClauseOpenShape colour} ≃
    {state : (Fin 11 → Fin 3) × (Fin 3 → Fin 3) //
      oneInThreeClauseEdgesProper state.1 ∧
        state.1 3 ≠ state.2 0 ∧
        state.1 4 ≠ state.2 1 ∧
        state.1 5 ≠ state.2 2} where
  toFun colour := by
    let state := oneInThreeClauseOpenExtract colour.1
    refine ⟨state, ?_⟩
    apply (oneInThreeClauseOpenFlagColour_iff state.1 state.2).mp
    change OpenShapeProperThreeColouring oneInThreeClauseOpenShape
      (oneInThreeClauseOpenFlagColour
        (oneInThreeClauseOpenExtract colour.1).1
        (oneInThreeClauseOpenExtract colour.1).2)
    rw [oneInThreeClauseOpenFlagColour_extract
      colour.1 colour.2]
    exact colour.2
  invFun state :=
    ⟨oneInThreeClauseOpenFlagColour state.1.1 state.1.2,
      (oneInThreeClauseOpenFlagColour_iff
        state.1.1 state.1.2).mpr state.2⟩
  left_inv colour := by
    apply Subtype.ext
    exact oneInThreeClauseOpenFlagColour_extract
      colour.1 colour.2
  right_inv state := by
    apply Subtype.ext
    exact oneInThreeClauseOpenExtract_flagColour
      state.1.1 state.1.2

end Undec.Core.Holant.Problem
