module

public import Undec.Core.Holant.Problem.NumberedThreeColouringCrossingBlockLabel
public import Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram

/-!
# Physical interval readout for the ordered east packet

The source-paid site selector uses first-match lookup in the crossing
offset table. For a checked east request, its selected darts lie in
the 740-dart intervals of the two requested cells, with predecessor
offsets 324 and 20 respectively.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinProgram

set_option maxHeartbeats 2000000

open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHalfMatrixGlueSchedule
open NumberedThreeColouringPhysicalCellTablesProgram
open NumberedThreeColouringPhysicalDisjointTablesProgram
open NumberedThreeColouringPhysicalSignalJoinFoldProgram

private theorem eastJoins_cells_mem
    (n : ℕ) (first second : ℕ × ℕ)
    (hrequest : (first, second) ∈ eastJoins n) :
    first ∈ halfMatrixCells n ∧ second ∈ halfMatrixCells n := by
  obtain ⟨cell, hcell, hpair⟩ :=
    List.mem_map.mp (show (first, second) ∈ eastJoins n from hrequest)
  obtain ⟨hvalid, heast⟩ := List.mem_filter.mp hcell
  obtain ⟨hfirst, hsecond⟩ := Prod.mk.inj hpair
  subst first
  subst second
  have hbounds := (halfMatrixCells_mem_iff n cell.1 cell.2).mp hvalid
  refine ⟨hvalid, (halfMatrixCells_mem_iff n
    (east cell).1 (east cell).2).mpr ?_⟩
  simp [east] at heast ⊢
  omega

private theorem crossingOffset_index_public
    (requests : List ((ℕ × ℕ) × Bool))
    (entry : (ℕ × ℕ) × ℕ)
    (hentry : entry ∈ (packetBlockOffsets (cellTables requests)).1) :
    ∃ index : ℕ,
      ∃ hindex : index < requests.length,
        entry.1 = requests[index].1 ∧
        entry.2 = 740 * index := by
  change entry ∈
    (cellTables requests).1.mapIdx
      (fun index row => (row.1, 740 * index)) at hentry
  obtain ⟨index, hindex, heq⟩ :=
    List.exists_of_mem_mapIdx hentry
  have hbound : index < requests.length := by
    simpa [cellTables] using hindex
  refine ⟨index, hbound, ?_, ?_⟩
  · have hcoord := congrArg Prod.fst heq
    simpa [cellTables] using hcoord.symm
  · exact (congrArg Prod.snd heq).symm

/-- The two public physical sites of a checked east request lie in
the crossing intervals of its stated cells. -/
theorem eastRequest_site_intervals
    (graph : NumberedThreeColouringGraph)
    (first second : ℕ × ℕ)
    (hrequest : (first, second) ∈ eastJoins graph.vertexCount) :
    let requests := graphHalfMatrixScheduleProgram.run graph
    ∃ i j : ℕ,
      ∃ (hi : i < requests.length) (hj : j < requests.length),
        requests[i].1 = first ∧
        requests[j].1 = second ∧
        graphSignalRequestSite graph (false, (first, second)) =
          (740 * i + 324, 740 * j + 20) := by
  let requests := graphHalfMatrixScheduleProgram.run graph
  let selected := graphSignalOffsetRowsProgram.run
    (graph, (false, (first, second)))
  have hchecked : CheckedSignalRequest graph false selected.1 selected.2 := by
    exact graphSignalOffsetRowsProgram_checked graph false first second hrequest
  have hfirstMem : selected.1 ∈
      (packetBlockOffsets (cellTables requests)).1 := by
    simpa [requests, graphCellTables] using hchecked.2.1
  have hsecondMem : selected.2 ∈
      (packetBlockOffsets (cellTables requests)).1 := by
    simpa [requests, graphCellTables] using hchecked.2.2
  obtain ⟨i, hi, hfirstCoord, hfirstOffset⟩ :=
    crossingOffset_index_public requests selected.1 hfirstMem
  obtain ⟨j, hj, hsecondCoord, hsecondOffset⟩ :=
    crossingOffset_index_public requests selected.2 hsecondMem
  have hcells := eastJoins_cells_mem graph.vertexCount first second hrequest
  have hfirstKey : first ∈
      ((graphBlockOffsetsProgram.run graph).1.map Prod.fst) := by
    simpa only [graphBlockOffsets_keys] using hcells.1
  have hsecondKey : second ∈
      ((graphBlockOffsetsProgram.run graph).1.map Prod.fst) := by
    simpa only [graphBlockOffsets_keys] using hcells.2
  have hfirstSelected : selected.1.1 = first := by
    simpa only [selected, graphSignalOffsetRowsProgram_run, Prod.fst] using
      (lookupOffsetRow_mem first (graphBlockOffsetsProgram.run graph).1
        hfirstKey).2
  have hsecondSelected : selected.2.1 = second := by
    simpa only [selected, graphSignalOffsetRowsProgram_run, Prod.snd] using
      (lookupOffsetRow_mem second (graphBlockOffsetsProgram.run graph).1
        hsecondKey).2
  refine ⟨i, j, hi, hj, ?_, ?_, ?_⟩
  · exact hfirstCoord.symm.trans hfirstSelected
  · exact hsecondCoord.symm.trans hsecondSelected
  · rw [graphSignalRequestSite, graphOneSignalJoinWithSitesProgram_run]
    change
      (globalSignalSites false selected.1 selected.2) =
        (740 * i + 324, 740 * j + 20)
    simpa [globalSignalSites, localSignalSites_east,
      hfirstOffset, hsecondOffset]

end Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinProgram
