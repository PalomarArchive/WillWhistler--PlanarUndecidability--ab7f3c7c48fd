module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellAdjacency
public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntSignalSitesProgram
public import Undec.Core.Holant.Source.PermutationWalk
public import Mathlib.Tactic

/-!
# Connectivity of indexed lower-triangle cells

The source schedule lists every lower-triangle cell exactly once.
This module transports the coordinate adjacency path to the actual
indices of the marked/unmarked Hunt cell block list.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellTablesProgram

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Source
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHalfMatrixGlueSchedule
open NumberedThreeColouringPhysicalSignalJoinFoldProgram
open NumberedThreeColouringHuntCellAdjacency

theorem sharedSide_cells_mem
    (n : ℕ) (first second : ℕ × ℕ)
    (h : SharedSide n first second) :
    first ∈ halfMatrixCells n ∧ second ∈ halfMatrixCells n := by
  rcases h with hsouth | heast
  · obtain ⟨cell, hcell, hp⟩ := List.mem_map.mp hsouth
    obtain ⟨hvalid, hguard⟩ := List.mem_filter.mp hcell
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    refine ⟨hvalid, (halfMatrixCells_mem_iff n
      (south cell).1 (south cell).2).mpr ?_⟩
    have hbounds := (halfMatrixCells_mem_iff n cell.1 cell.2).mp hvalid
    simp [south] at hguard ⊢
    omega

  · obtain ⟨cell, hcell, hp⟩ := List.mem_map.mp heast
    obtain ⟨hvalid, hguard⟩ := List.mem_filter.mp hcell
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    refine ⟨hvalid, (halfMatrixCells_mem_iff n
      (east cell).1 (east cell).2).mpr ?_⟩
    have hbounds := (halfMatrixCells_mem_iff n cell.1 cell.2).mp hvalid
    simp [east] at hguard ⊢
    omega

/-- Looking up a listed cell coordinate recovers its original physical
block index, since the source schedule lists each cell once. -/
theorem graphHuntCellFin_index
    (graph : NumberedThreeColouringGraph)
    (index : Fin (graphHalfMatrixScheduleProgram.run graph).length)
    (hcell : ((graphHalfMatrixScheduleProgram.run graph)[index.val]).1 ∈
      halfMatrixCells graph.vertexCount) :
    graphHuntCellFin graph
      ((graphHalfMatrixScheduleProgram.run graph)[index.val]).1 hcell =
        index := by
  let requests := graphHalfMatrixScheduleProgram.run graph
  have hcoordNodup : (requests.map Prod.fst).Nodup := by
    rw [graphRequests_coordinates]
    exact halfMatrixCells_nodup graph.vertexCount
  apply Fin.ext
  change (requests.map Prod.fst).idxOf requests[index.val].1 = index.val
  have hbound : index.val < (requests.map Prod.fst).length := by
    simpa only [List.length_map, requests] using index.isLt
  simpa only [List.getElem_map] using
    (List.Nodup.idxOf_getElem hcoordNodup index.val hbound)

/-- The index graph of source-paid Hunt cells is connected by the
checked south/east requests, independently of edge marks. -/
theorem graphHuntCellIndices_connected
    (graph : NumberedThreeColouringGraph)
    (hwidth : 1 < graph.vertexCount) :
    ∀ first second : Fin
      (graphHalfMatrixScheduleProgram.run graph).length,
      Relation.EqvGen
        (fun i j => SharedSide graph.vertexCount
          (graphHalfMatrixScheduleProgram.run graph)[i.val].1
          (graphHalfMatrixScheduleProgram.run graph)[j.val].1)
        first second := by
  let requests := graphHalfMatrixScheduleProgram.run graph
  have hrootCell : (1, 0) ∈ halfMatrixCells graph.vertexCount :=
    (halfMatrixCells_mem_iff graph.vertexCount 1 0).mpr
      ⟨by omega, by omega⟩
  let root := graphHuntCellFin graph (1, 0) hrootCell
  let indexOfCell (cell : ℕ × ℕ) : Fin requests.length :=
    if hcell : cell ∈ halfMatrixCells graph.vertexCount then
      graphHuntCellFin graph cell hcell else root
  have hindexOfCell (cell : ℕ × ℕ)
      (hcell : cell ∈ halfMatrixCells graph.vertexCount) :
      indexOfCell cell = graphHuntCellFin graph cell hcell := by
    simp [indexOfCell, hcell]
  have hcoordinate (cell : ℕ × ℕ)
      (hcell : cell ∈ halfMatrixCells graph.vertexCount) :
      requests[(indexOfCell cell).val].1 = cell := by
    simpa [indexOfCell, hcell, requests] using
      (graphHuntCellFin_coordinate graph cell hcell)
  have hmap (first second : ℕ × ℕ)
      (h : SharedSide graph.vertexCount first second) :
      Relation.EqvGen
        (fun i j : Fin requests.length => SharedSide graph.vertexCount
          requests[i.val].1 requests[j.val].1)
        (indexOfCell first) (indexOfCell second) := by
    have hcells := sharedSide_cells_mem graph.vertexCount first second h
    apply Relation.EqvGen.rel
    simpa only [hcoordinate first hcells.1,
      hcoordinate second hcells.2] using h
  have hcoordNodup : (requests.map Prod.fst).Nodup := by
    rw [graphRequests_coordinates]
    exact halfMatrixCells_nodup graph.vertexCount
  have hindex (index : Fin requests.length) :
      indexOfCell requests[index.val].1 = index := by
    have hcell : requests[index.val].1 ∈
        halfMatrixCells graph.vertexCount := by
      rw [← graphRequests_coordinates]
      exact List.mem_map.mpr
        ⟨requests[index.val], List.getElem_mem .., rfl⟩
    rw [hindexOfCell _ hcell]
    apply Fin.ext
    change (requests.map Prod.fst).idxOf requests[index.val].1 = index.val
    have hbound : index.val < (requests.map Prod.fst).length := by
      simpa using index.isLt
    simpa only [List.getElem_map] using
      (List.Nodup.idxOf_getElem hcoordNodup index.val hbound)
  intro first second
  have reachRoot (index : Fin requests.length) :
      Relation.EqvGen
        (fun i j : Fin requests.length => SharedSide graph.vertexCount
          requests[i.val].1 requests[j.val].1)
        index root := by
    have hcell : requests[index.val].1 ∈
        halfMatrixCells graph.vertexCount := by
      rw [← graphRequests_coordinates]
      exact List.mem_map.mpr
        ⟨requests[index.val], List.getElem_mem .., rfl⟩
    have hpath := validCell_reaches_root graph.vertexCount
      requests[index.val].1.1 requests[index.val].1.2 hcell
    have hmapped := Permutation.eqvGen_map_of_rel
      indexOfCell (fun a b hab => hmap a b hab) hpath
    simpa only [hindex index,
      hindexOfCell (1, 0) hrootCell] using hmapped
  exact Relation.EqvGen.trans first root second
    (reachRoot first) (reachRoot second).symm

end Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellTablesProgram
