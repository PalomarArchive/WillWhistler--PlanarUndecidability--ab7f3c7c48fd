module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntFullPortColour
public import Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldColour

/-!
# Exact fixed-carrier colour law for the complete Hunt join word

All physical cells are present before any join. This module filters
their independent colourings by the south/east and diagonal boundary
equalities printed by the actual source-paid writer. Successive vertex
orbit separation remains an explicit geometric hypothesis.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHuntCellTablesProgram
open NumberedThreeColouringPhysicalSignalJoinFoldColour

/-- The current-vertex resource needed for the literal full join word. -/
def GraphHuntFullJoinOrbitGeometry
    (graph : NumberedThreeColouringGraph) : Prop :=
  SignalJoinOrbitSeparated
    (graphHuntSignalInitialMap graph)
    (graphHuntFullTypedSites graph)

/-- Proper colourings of the final fixed-carrier map are exactly
proper forest colourings whose independent cells satisfy all three
source-paid port-equality packets. -/
theorem graphHuntFullJoinedMap_colour_iff
    (graph : NumberedThreeColouringGraph)
    (hseparate : GraphHuntFullJoinOrbitGeometry graph)
    (colour : Fin (huntCellForestCode
      (graphHalfMatrixScheduleProgram.run graph)).dartCount → Fin 3) :
    ProperThreeColouring (graphHuntFullJoinedMap graph).val
        (stateColour (graphHuntFullJoinedMap graph) colour) ↔
      ∃ hforest : ProperThreeColouring
          (huntCellForestCode (graphHalfMatrixScheduleProgram.run graph)) colour,
        let family := huntForestProperColouringEquiv
          (graphHalfMatrixScheduleProgram.run graph) ⟨colour, hforest⟩
        HuntSouthEastBoundaryEqualities graph family ∧
          HuntDiagonalBoundaryEqualities graph family := by
  have hfold := proper_joinFold_iff
    (graphHuntSignalInitialMap graph)
    (graphHuntFullTypedSites graph) hseparate colour
  have hinit :
      stateColour (graphHuntSignalInitialMap graph) colour = colour := by
    funext dart
    rfl
  rw [hinit] at hfold
  constructor
  · intro hfinal
    obtain ⟨hforest, hsites⟩ := hfold.mp hfinal
    exact ⟨hforest,
      (graphHuntFullTypedSites_iff_localBoundaries
        graph ⟨colour, hforest⟩).mp hsites⟩
  · rintro ⟨hforest, hbound⟩
    apply hfold.mpr
    exact ⟨hforest,
      (graphHuntFullTypedSites_iff_localBoundaries
        graph ⟨colour, hforest⟩).mpr hbound⟩

/-- The fixed dart numbering induces a bijection on all colour tables. -/
def fixedStateColourEquiv {n : ℕ} (state : FixedDartMap n) :
    (Fin n → Fin 3) ≃ (Fin state.val.dartCount → Fin 3) where
  toFun := stateColour state
  invFun := fun colour index =>
    colour (Fin.cast state.property.symm index)
  left_inv colour := by
    funext index
    simp [stateColour]
  right_inv colour := by
    funext index
    simp [stateColour]

/-- Proper independent forest colourings obeying the literal
source-paid boundary joins. -/
def HuntFullFilteredForestColourings
    (graph : NumberedThreeColouringGraph) :=
  {colour : CellColouring
      (huntCellForestCode (graphHalfMatrixScheduleProgram.run graph)) //
    let family := huntForestProperColouringEquiv
      (graphHalfMatrixScheduleProgram.run graph) colour
    HuntSouthEastBoundaryEqualities graph family ∧
      HuntDiagonalBoundaryEqualities graph family}

/-- The same filtered set, after splitting the forest into exactly one
proper colouring per physical Hunt cell. -/
def HuntFullAcceptedCellFamilies
    (graph : NumberedThreeColouringGraph) :=
  {family : ProperCellTables
      (huntCellBlockCodes (graphHalfMatrixScheduleProgram.run graph)) //
    HuntSouthEastBoundaryEqualities graph family ∧
      HuntDiagonalBoundaryEqualities graph family}

/-- The map's raw proper colourings are in bijection with the full
source-paid filtered cell family, conditional on the precise
current-vertex orbit resource. No scalar factor enters the joins. -/
noncomputable def graphHuntFullColouringEquiv
    (graph : NumberedThreeColouringGraph)
    (hseparate : GraphHuntFullJoinOrbitGeometry graph) :
    CellColouring (graphHuntFullJoinedMap graph).val ≃
      HuntFullAcceptedCellFamilies graph := by
  let final := graphHuntFullJoinedMap graph
  let rawToFixed :
      CellColouring final.val ≃
        {colour : Fin (huntCellForestCode
          (graphHalfMatrixScheduleProgram.run graph)).dartCount → Fin 3 //
          ProperThreeColouring final.val
            (stateColour final colour)} := by
    exact (fixedStateColourEquiv final).symm.subtypeEquiv
      (fun colour => by rfl)
  let fixedToForest :
      {colour : Fin (huntCellForestCode
          (graphHalfMatrixScheduleProgram.run graph)).dartCount → Fin 3 //
          ProperThreeColouring final.val
            (stateColour final colour)} ≃
        HuntFullFilteredForestColourings graph := {
    toFun := fun colour =>
      let h := (graphHuntFullJoinedMap_colour_iff
        graph hseparate colour.1).mp colour.2
      ⟨⟨colour.1, h.choose⟩, h.choose_spec⟩
    invFun := fun colour =>
      ⟨colour.1.1,
        (graphHuntFullJoinedMap_colour_iff
          graph hseparate colour.1.1).mpr
          ⟨colour.1.2, colour.2⟩⟩
    left_inv := by
      intro colour
      apply Subtype.ext
      rfl
    right_inv := by
      intro colour
      apply Subtype.ext
      apply Subtype.ext
      rfl
  }
  exact (rawToFixed.trans fixedToForest).trans
    ((huntForestProperColouringEquiv
      (graphHalfMatrixScheduleProgram.run graph)).subtypeEquiv
        (fun colour => by rfl))

/-- Exact fixed-carrier cardinality bridge from the final physical
map to per-cell colourings filtered by south/east/turn equality. -/
theorem graphHuntFullColouring_card_eq_cellFamilies
    (graph : NumberedThreeColouringGraph)
    (hseparate : GraphHuntFullJoinOrbitGeometry graph) :
    Nat.card (CellColouring (graphHuntFullJoinedMap graph).val) =
      Nat.card (HuntFullAcceptedCellFamilies graph) :=
  Nat.card_congr (graphHuntFullColouringEquiv graph hseparate)

end Undec.Core.Holant.Problem
