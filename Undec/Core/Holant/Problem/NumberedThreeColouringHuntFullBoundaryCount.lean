module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntForestFibreCount

/-!
# Boundary-assignment count for the complete physical Hunt writer

The final map's colouring count is a sum over one W/N/E/S assignment
per allocated cell. The summand is exactly `2 ^ cellCount` when every
local crossing and all source-paid south/east/diagonal equalities hold.
The evolving vertex-orbit resource is explicit; planarity is a
separate property of the final map.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHalfMatrixGlueSchedule
open NumberedThreeColouringHuntCellTablesProgram
open NumberedThreeColouringPhysicalSignalJoinFoldProgram
open scoped Classical

set_option maxHeartbeats 2000000

/-- The boundary constraints printed by the full source-paid Hunt
join packet, read directly on indexed four-port cell boundaries. -/
def HuntFullBoundaryCompatible
    (graph : NumberedThreeColouringGraph)
    (boundary : HuntCellBoundaryAssignment
      (graphHalfMatrixScheduleProgram.run graph)) : Prop :=
  (∀ request (hrequest : request ∈ graphSignalRequests graph),
    let valid := graphHuntSignalRequest_validCells graph request hrequest
    boundary (graphHuntCellFin graph request.2.1 valid.1)
        (if request.1 then 3 else 2) =
      boundary (graphHuntCellFin graph request.2.2 valid.2)
        (if request.1 then 1 else 0)) ∧
  (∀ pair (hpair : pair ∈ diagonalTurns graph.vertexCount),
    let valid := graphHuntDiagonalTurn_validCells graph pair hpair
    boundary (graphHuntCellFin graph pair.1 valid.1) 1 =
      boundary (graphHuntCellFin graph pair.2 valid.2) 2)

theorem huntFullBoundaryCompatible_iff
    (graph : NumberedThreeColouringGraph)
    (family : ProperCellTables
      (huntCellBlockCodes (graphHalfMatrixScheduleProgram.run graph))) :
    HuntFullBoundaryCompatible graph
      (family.huntBoundaries (graphHalfMatrixScheduleProgram.run graph)) ↔
      HuntSouthEastBoundaryEqualities graph family ∧
        HuntDiagonalBoundaryEqualities graph family := by
  simp only [HuntFullBoundaryCompatible,
    ProperCellTables.huntBoundaries,
    HuntSouthEastBoundaryEqualities,
    HuntDiagonalBoundaryEqualities]

/-- Exact 2-power boundary-assignment count for the complete literal
MapCode. Every cell is allocated before the joins; the joins impose
only the displayed equalities, with no additional colour factor. -/
theorem graphHuntFullColouring_card_eq_boundarySum
    (graph : NumberedThreeColouringGraph)
    (hseparate : GraphHuntFullJoinOrbitGeometry graph) :
    Nat.card (CellColouring (graphHuntFullJoinedMap graph).val) =
      ∑ boundary : HuntCellBoundaryAssignment
          (graphHalfMatrixScheduleProgram.run graph),
        if HuntFullBoundaryCompatible graph boundary ∧
            HuntAllCellsAccepted
              (graphHalfMatrixScheduleProgram.run graph) boundary
          then 2 ^ (graphHalfMatrixScheduleProgram.run graph).length
          else 0 := by
  rw [graphHuntFullColouring_card_eq_cellFamilies graph hseparate]
  let e : HuntFullAcceptedCellFamilies graph ≃
      {family : ProperCellTables
        (huntCellBlockCodes (graphHalfMatrixScheduleProgram.run graph)) //
        HuntFullBoundaryCompatible graph
          (family.huntBoundaries
            (graphHalfMatrixScheduleProgram.run graph))} :=
    (Equiv.refl _).subtypeEquiv fun family =>
      (huntFullBoundaryCompatible_iff graph family).symm
  exact (Nat.card_congr e).trans
    (huntForest_filtered_card
      (graphHalfMatrixScheduleProgram.run graph)
      (HuntFullBoundaryCompatible graph))

/-- Accepted physical boundary assignments, before the two internal
colourings of each cell are chosen. -/
def HuntFullAcceptedBoundaries
    (graph : NumberedThreeColouringGraph) :=
  {boundary : HuntCellBoundaryAssignment
      (graphHalfMatrixScheduleProgram.run graph) //
    HuntFullBoundaryCompatible graph boundary ∧
      HuntAllCellsAccepted
        (graphHalfMatrixScheduleProgram.run graph) boundary}

noncomputable instance (graph : NumberedThreeColouringGraph) :
    Fintype (HuntFullAcceptedBoundaries graph) := by
  classical
  unfold HuntFullAcceptedBoundaries
  infer_instance

/-- The exact physical factor is two choices per Hunt cell. The
remaining cardinality is purely the accepted four-port grid semantics. -/
theorem graphHuntFullColouring_card_eq_power_mul_boundaries
    (graph : NumberedThreeColouringGraph)
    (hseparate : GraphHuntFullJoinOrbitGeometry graph) :
    Nat.card (CellColouring (graphHuntFullJoinedMap graph).val) =
      2 ^ (graphHalfMatrixScheduleProgram.run graph).length *
        Nat.card (HuntFullAcceptedBoundaries graph) := by
  classical
  let predicate : HuntCellBoundaryAssignment
      (graphHalfMatrixScheduleProgram.run graph) → Prop :=
    fun boundary => HuntFullBoundaryCompatible graph boundary ∧
      HuntAllCellsAccepted
        (graphHalfMatrixScheduleProgram.run graph) boundary
  have hcard : Nat.card (HuntFullAcceptedBoundaries graph) =
      ∑ boundary : HuntCellBoundaryAssignment
          (graphHalfMatrixScheduleProgram.run graph),
        if predicate boundary then 1 else 0 := by
    rw [Nat.card_eq_fintype_card]
    change Fintype.card
      {boundary : HuntCellBoundaryAssignment
        (graphHalfMatrixScheduleProgram.run graph) //
        predicate boundary} = _
    rw [Fintype.card_subtype,
      Finset.card_filter]
  rw [graphHuntFullColouring_card_eq_boundarySum graph hseparate]
  change (∑ boundary, if predicate boundary
    then 2 ^ (graphHalfMatrixScheduleProgram.run graph).length else 0) = _
  calc
    _ = (∑ boundary, if predicate boundary then 1 else 0) *
        2 ^ (graphHalfMatrixScheduleProgram.run graph).length := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro boundary _
      split_ifs <;> simp
    _ = _ := by rw [← hcard, Nat.mul_comm]

end Undec.Core.Holant.Problem
