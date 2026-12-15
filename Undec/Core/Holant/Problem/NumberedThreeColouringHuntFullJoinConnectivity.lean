module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntIndexedAdjacency
public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntFullJoinFoldProgram
public import Undec.Core.Holant.Problem.PlanarPottsDisjointSumListIndexedConnectivity
public import Mathlib.Tactic

/-!
# Connectivity of the physical Hunt grid

South/east site pairs connect the indexed cell adjacency graph.
Diagonal turns are extra joins. The resulting connectedness theorem
requires only current vertex-orbit separation, with no face premise.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellTablesProgram

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.Potts
open Undec.Core.Holant.Source
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringPhysicalSignalJoinFoldProgram
open NumberedThreeColouringHuntCellAdjacency

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- The printed block at the same position as a source request. -/
def physicalBlockIndex
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length) :
    Fin (huntCellBlockCodes requests).length :=
  ⟨index.val, by simp [huntCellBlockCodes]⟩

private def huntCellBlockCorner
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length) (side : Fin 4) :
    Fin (huntCellBlockCodes requests)[(physicalBlockIndex requests index).val].dartCount :=
  ⟨(huntCellLocalCorner requests[index.val].2 side).val,
    by simp [physicalBlockIndex, huntCellBlockCodes, huntCellCode_dartCount]⟩

private theorem huntCellBlockCorner_eq_forest
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length) (side : Fin 4) :
    disjointSumListBlockDart huntCellEmptyCode
      (huntCellBlockCodes requests) (physicalBlockIndex requests index)
      (huntCellBlockCorner requests index side) =
        huntCellForestCorner requests index side := by
  apply Fin.ext
  simp only [disjointSumListBlockDart, huntCellForestCorner_val,
    huntCellBlockOffset, huntCellEmptyCode, zero_add,
    huntCellBlockCorner, physicalBlockIndex, Fin.val_mk]
  simp [huntCellBlockCodes, List.map_map, Function.comp_def,
    huntCellCode_dartCount]

private theorem huntCellBlockCodes_positive
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin (huntCellBlockCodes requests).length) :
    0 < (huntCellBlockCodes requests)[index.val].dartCount := by
  have hindex : index.val < requests.length := by
    simpa [huntCellBlockCodes] using index.isLt
  have hget : (huntCellBlockCodes requests)[index.val] =
      huntCellCode requests[index.val].2 := by
    simp [huntCellBlockCodes]
  rw [hget, huntCellCode_dartCount]
  cases requests[index.val].2 <;> decide

private theorem huntCellBlockCodes_isPlane
    (requests : List ((ℕ × ℕ) × Bool)) :
    ∀ code ∈ huntCellBlockCodes requests, code.IsPlane := by
  intro code hcode
  obtain ⟨request, _, rfl⟩ := List.mem_map.mp hcode
  cases request.2
  · exact huntWeakCrossoverCode_isPlane
  · exact huntMarkedCellCode_isPlane

private theorem graphHuntFullTypedSite_mem_of_values
    (graph : NumberedThreeColouringGraph)
    (site : Fin (huntCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount ×
      Fin (huntCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount)
    (hvalues : (site.1.val, site.2.val) ∈ graphHuntFullSites graph) :
    site ∈ graphHuntFullTypedSites graph := by
  have hmapped : (site.1.val, site.2.val) ∈
      (graphHuntFullTypedSites graph).map
        (fun candidate => (candidate.1.val, candidate.2.val)) := by
    rw [← graphHuntFullTypedSites_values]
    exact hvalues
  obtain ⟨candidate, hcandidate, heq⟩ := List.mem_map.mp hmapped
  have hsite : candidate = site := by
    apply Prod.ext <;> apply Fin.ext
    · exact congrArg Prod.fst heq
    · exact congrArg Prod.snd heq
  exact hsite ▸ hcandidate

/-- Every checked south/east adjacency edge is represented by one
literal typed corner pair in the complete Hunt numeric writer. -/
theorem graphHuntFullSites_blockLink
    (graph : NumberedThreeColouringGraph)
    (first second : Fin
      (graphHalfMatrixScheduleProgram.run graph).length)
    (hlink : SharedSide graph.vertexCount
      ((graphHalfMatrixScheduleProgram.run graph)[first.val]).1
      ((graphHalfMatrixScheduleProgram.run graph)[second.val]).1) :
    let requests := graphHalfMatrixScheduleProgram.run graph
    ∃ (left : Fin (huntCellBlockCodes requests)[
          (physicalBlockIndex requests first).val].dartCount)
      (right : Fin (huntCellBlockCodes requests)[
          (physicalBlockIndex requests second).val].dartCount)
      (site : Fin (huntCellForestCode requests).dartCount ×
        Fin (huntCellForestCode requests).dartCount),
      site ∈ graphHuntFullTypedSites graph ∧
        site.1 = disjointSumListBlockDart huntCellEmptyCode
          (huntCellBlockCodes requests)
          (physicalBlockIndex requests first) left ∧
        site.2 = disjointSumListBlockDart huntCellEmptyCode
          (huntCellBlockCodes requests)
          (physicalBlockIndex requests second) right := by
  let requests := graphHalfMatrixScheduleProgram.run graph
  let firstCell := requests[first.val].1
  let secondCell := requests[second.val].1
  have hcells := sharedSide_cells_mem graph.vertexCount
    firstCell secondCell hlink
  have hfirstIndex := graphHuntCellFin_index graph first hcells.1
  have hsecondIndex := graphHuntCellFin_index graph second hcells.2
  rcases hlink with hsouth | heast
  · let request : SignalRequest := (true, (firstCell, secondCell))
    have hrequest : request ∈ graphSignalRequests graph := by
      apply List.mem_append.mpr
      left
      exact List.mem_map.mpr ⟨(firstCell, secondCell), hsouth, rfl⟩
    have hchecked := graphHuntSignalSite_checked graph request hrequest
    dsimp only at hchecked
    rw [hfirstIndex, hsecondIndex] at hchecked
    have hnumeric : graphHuntSignalSite graph request =
        ((huntCellForestCorner requests first 3).val,
         (huntCellForestCorner requests second 1).val) := by
      simpa only [request, firstCell, secondCell, requests,
        ite_true] using hchecked
    have hsite :
        (huntCellForestCorner requests first 3,
          huntCellForestCorner requests second 1) ∈
            graphHuntFullTypedSites graph := by
      apply graphHuntFullTypedSite_mem_of_values
      apply List.mem_append.mpr
      left
      rw [← hnumeric]
      exact List.mem_map.mpr ⟨request, hrequest, rfl⟩
    refine ⟨huntCellBlockCorner requests first 3,
      huntCellBlockCorner requests second 1,
      (huntCellForestCorner requests first 3,
        huntCellForestCorner requests second 1), hsite, ?_, ?_⟩
    · exact (huntCellBlockCorner_eq_forest requests first 3).symm
    · exact (huntCellBlockCorner_eq_forest requests second 1).symm
  · let request : SignalRequest := (false, (firstCell, secondCell))
    have hrequest : request ∈ graphSignalRequests graph := by
      apply List.mem_append.mpr
      right
      exact List.mem_map.mpr ⟨(firstCell, secondCell), heast, rfl⟩
    have hchecked := graphHuntSignalSite_checked graph request hrequest
    dsimp only at hchecked
    rw [hfirstIndex, hsecondIndex] at hchecked
    have hnumeric : graphHuntSignalSite graph request =
        ((huntCellForestCorner requests first 2).val,
         (huntCellForestCorner requests second 0).val) := by
      simpa [request, firstCell, secondCell, requests] using hchecked
    have hsite :
        (huntCellForestCorner requests first 2,
          huntCellForestCorner requests second 0) ∈
            graphHuntFullTypedSites graph := by
      apply graphHuntFullTypedSite_mem_of_values
      apply List.mem_append.mpr
      left
      rw [← hnumeric]
      exact List.mem_map.mpr ⟨request, hrequest, rfl⟩
    refine ⟨huntCellBlockCorner requests first 2,
      huntCellBlockCorner requests second 0,
      (huntCellForestCorner requests first 2,
        huntCellForestCorner requests second 0), hsite, ?_, ?_⟩
    · exact (huntCellBlockCorner_eq_forest requests first 2).symm
    · exact (huntCellBlockCorner_eq_forest requests second 0).symm


/-- The source request at the same position as a printed block. -/
def forestToRequest
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin (huntCellBlockCodes requests).length) :
    Fin requests.length :=
  ⟨index.val, by
    simpa only [huntCellBlockCodes, List.length_map] using index.isLt⟩

private theorem physicalBlockIndex_forestToRequest
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin (huntCellBlockCodes requests).length) :
    physicalBlockIndex requests (forestToRequest requests index) =
      index := Fin.ext rfl

private theorem forestToRequest_physicalBlockIndex
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length) :
    forestToRequest requests (physicalBlockIndex requests index) =
      index := Fin.ext rfl

theorem graphHuntFullSites_blockLinkByBlock
    (graph : NumberedThreeColouringGraph)
    (first second : Fin (huntCellBlockCodes
      (graphHalfMatrixScheduleProgram.run graph)).length)
    (hlink : SharedSide graph.vertexCount
      ((graphHalfMatrixScheduleProgram.run graph)[
        (forestToRequest (graphHalfMatrixScheduleProgram.run graph)
          first).val]).1
      ((graphHalfMatrixScheduleProgram.run graph)[
        (forestToRequest (graphHalfMatrixScheduleProgram.run graph)
          second).val]).1) :
    let requests := graphHalfMatrixScheduleProgram.run graph
    let blocks := huntCellBlockCodes requests
    ∃ (left : Fin blocks[first.val].dartCount)
      (right : Fin blocks[second.val].dartCount)
      (site : Fin (disjointSumList huntCellEmptyCode blocks).dartCount ×
        Fin (disjointSumList huntCellEmptyCode blocks).dartCount),
      site ∈ graphHuntFullTypedSites graph ∧
        site.1 = disjointSumListBlockDart huntCellEmptyCode
          blocks first left ∧
        site.2 = disjointSumListBlockDart huntCellEmptyCode
          blocks second right := by
  let requests := graphHalfMatrixScheduleProgram.run graph
  have hphysical := graphHuntFullSites_blockLink graph
    (forestToRequest requests first) (forestToRequest requests second)
    hlink
  rcases hphysical with ⟨left, right, site, hsite, hleft, hright⟩
  let left' : Fin (huntCellBlockCodes requests)[first.val].dartCount :=
    ⟨left.val, by
      simpa only [physicalBlockIndex, forestToRequest, Fin.val_mk]
        using left.isLt⟩
  let right' : Fin (huntCellBlockCodes requests)[second.val].dartCount :=
    ⟨right.val, by
      simpa only [physicalBlockIndex, forestToRequest, Fin.val_mk]
        using right.isLt⟩
  refine ⟨left', right', site, hsite, ?_, ?_⟩
  · apply Fin.ext
    have hval := congrArg Fin.val hleft
    simpa only [disjointSumListBlockDart, physicalBlockIndex,
      forestToRequest, left', Fin.val_mk] using hval
  · apply Fin.ext
    have hval := congrArg Fin.val hright
    simpa only [disjointSumListBlockDart, physicalBlockIndex,
      forestToRequest, right', Fin.val_mk] using hval

/-- The source cell-index path remains connected when indices are
viewed in the physically printed 64/66-dart block list. -/
theorem graphHuntBlockIndices_connected
    (graph : NumberedThreeColouringGraph)
    (hwidth : 1 < graph.vertexCount) :
    ∀ first second : Fin (huntCellBlockCodes
      (graphHalfMatrixScheduleProgram.run graph)).length,
      Relation.EqvGen
        (fun i j => SharedSide graph.vertexCount
          ((graphHalfMatrixScheduleProgram.run graph)[
            (forestToRequest (graphHalfMatrixScheduleProgram.run graph)
              i).val]).1
          ((graphHalfMatrixScheduleProgram.run graph)[
            (forestToRequest (graphHalfMatrixScheduleProgram.run graph)
              j).val]).1)
        first second := by
  let requests := graphHalfMatrixScheduleProgram.run graph
  intro first second
  have hpath := graphHuntCellIndices_connected graph hwidth
    (forestToRequest requests first) (forestToRequest requests second)
  have hlift : Relation.EqvGen
      (fun i j : Fin (huntCellBlockCodes requests).length =>
        SharedSide graph.vertexCount
          requests[(forestToRequest requests i).val].1
          requests[(forestToRequest requests j).val].1)
      (physicalBlockIndex requests (forestToRequest requests first))
      (physicalBlockIndex requests (forestToRequest requests second)) :=
    Permutation.eqvGen_map_of_rel (physicalBlockIndex requests)
      (fun left right hside => Relation.EqvGen.rel _ _
        (by simpa only [forestToRequest_physicalBlockIndex] using hside))
      hpath
  have hfirst : physicalBlockIndex requests
      (forestToRequest requests first) = first :=
    physicalBlockIndex_forestToRequest requests first
  have hsecond : physicalBlockIndex requests
      (forestToRequest requests second) = second :=
    physicalBlockIndex_forestToRequest requests second
  simpa only [hfirst, hsecond] using hlift

/-- Once-used physical corner joins connect the whole printed Hunt
grid at every width at least two. This statement needs no face or
planarity certificate. -/
theorem graphHuntFullJoinedMap_connected_of_distinctVertices
    (graph : NumberedThreeColouringGraph)
    (hwidth : 1 < graph.vertexCount)
    (hseparate :
      (graphHuntSignalInitialMap graph).DistinctVertexJoinSchedule
        (huntCellForestCode_isPlanar
          (graphHalfMatrixScheduleProgram.run graph)).1
        (graphHuntFullTypedSites graph)) :
    (graphHuntFullJoinedMap graph).val.Connected := by
  let requests := graphHalfMatrixScheduleProgram.run graph
  let blocks := huntCellBlockCodes requests
  have hwell : ∀ code ∈ blocks, code.WellFormed := by
    intro code hcode
    exact (huntCellBlockCodes_isPlane requests code hcode).1
  have hconnected : ∀ code ∈ blocks, code.Connected := by
    intro code hcode
    exact (huntCellBlockCodes_isPlane requests code hcode).2.2.1
  have hseparate' :
      FixedDartMap.DistinctVertexJoinSchedule
        (⟨disjointSumList huntCellEmptyCode blocks, rfl⟩ :
          FixedDartMap (disjointSumList huntCellEmptyCode blocks).dartCount)
        (disjointSumList_wellFormed huntCellEmptyCode blocks
          huntCellEmptyCode_isPlanar.1 hwell)
        (graphHuntFullTypedSites graph) := by
    simpa only [graphHuntSignalInitialMap,
      huntCellForestCode, blocks, requests] using hseparate
  have h := disjointSumList_joinFold_connected_of_block_links
    huntCellEmptyCode blocks huntCellEmptyCode_isPlanar.1
    rfl hwell hconnected
    (huntCellBlockCodes_positive requests)
    (graphHuntFullTypedSites graph) hseparate'
    (fun i j => SharedSide graph.vertexCount
      requests[(forestToRequest requests i).val].1
      requests[(forestToRequest requests j).val].1)
    (graphHuntFullSites_blockLinkByBlock graph)
    (graphHuntBlockIndices_connected graph hwidth)
  simpa only [graphHuntFullJoinedMap,
    graphHuntSignalInitialMap, huntCellForestCode,
    blocks, requests] using h

end Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellTablesProgram
