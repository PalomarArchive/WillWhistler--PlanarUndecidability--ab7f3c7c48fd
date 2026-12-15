module

public import Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalEastFirstPairSeparation

/-!
# Exact east-prefix face step and repeated-gap face certificate

The graph-indexed physical east packet is row-major. Each prefix
updates the compact face permutation by the output swap at its next
physical E/W target pair. For a repeated-gap request, the active
marked word places both targets on one actual physical face.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram

set_option maxHeartbeats 2000000

open Equiv Equiv.Perm
open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHalfMatrixGlueSchedule
open NumberedThreeColouringPhysicalDisjointTablesProgram
open NumberedThreeColouringPhysicalSignalJoinProgram
open NumberedThreeColouringEastActiveWord

local notation:max "southCount" graph:arg =>
  List.length (southJoins (NumberedThreeColouringGraph.vertexCount graph))

local notation:max "eastCount" graph:arg =>
  List.length (eastJoins (NumberedThreeColouringGraph.vertexCount graph))

theorem graphEastBoundaryPrefix_step
    (graph : NumberedThreeColouringGraph)
    (i : Fin (eastCount graph)) :
    let requests := graphHalfMatrixScheduleProgram.run graph
    let start := boundaryShift requests.length
    let packet := graphSignalBoundaryPacket graph
    let entry := eastEntryAt graph i
    FixedDartMap.boundaryPermFold start
      (packet.take (southCount graph + i.val + 1)) =
        swap entry.2.1 entry.2.2 *
          FixedDartMap.boundaryPermFold start
            (packet.take (southCount graph + i.val)) := by
  let packet := graphSignalBoundaryPacket graph
  let index := southCount graph + i.val
  have hlength : packet.length = southCount graph + eastCount graph := by
    simp [packet, graphSignalBoundaryPacket,
      graphSouthBoundaryPacket_length,
      graphEastBoundaryPacket_length]
  have hindex : index < packet.length := by
    rw [hlength]
    dsimp [index]
    omega
  have hentry : packet[index] = eastEntryAt graph i := by
    simpa only [packet, index] using
      graphSignalBoundaryPacket_east_getElem graph i
  change FixedDartMap.boundaryPermFold
      (boundaryShift (graphHalfMatrixScheduleProgram.run graph).length)
      (packet.take (index + 1)) =
        swap (eastEntryAt graph i).2.1 (eastEntryAt graph i).2.2 *
          FixedDartMap.boundaryPermFold
            (boundaryShift (graphHalfMatrixScheduleProgram.run graph).length)
            (packet.take index)
  rw [List.take_succ_eq_append_getElem hindex]
  simp only [FixedDartMap.boundaryPermFold, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  rw [hentry]

/-- When the next east request stays within an already active column
gap, both of its literal E/W targets lie on one face in the current
physical map. The premise is the exact current active-word return
presentation, not a source-cell heuristic. -/
theorem graphEastRepeatedSignal_sameFace_of_active
    (graph : NumberedThreeColouringGraph)
    (hbase : 2 ≤ graph.vertexCount)
    (i : Fin (eastCount graph))
    (hgap : (eastPairAt graph i).1.2 + 2 <
      (eastPairAt graph i).1.1)
    (hactive :
      let requests := graphHalfMatrixScheduleProgram.run graph
      let boundary := FixedDartMap.boundaryPermFold
        (boundaryShift requests.length)
        ((graphSignalBoundaryPacket graph).take
          (southCount graph + i.val))
      FirstReturnOnMarked boundary
        {point | point ∈ physicalActiveWord graph hbase
          (eastPairAt graph i).1.1 (eastPairAt graph i).1.2}
        (List.formPerm (physicalActiveWord graph hbase
          (eastPairAt graph i).1.1 (eastPairAt graph i).1.2))) :
    let requests := graphHalfMatrixScheduleProgram.run graph
    let state := graphSignalInitialMap graph
    let current := state.joinFold
      ((graphSignalTypedSites graph).take (southCount graph + i.val))
    let site := eastSiteAt graph i
    (current.val.facePermutation
      (state.joinFold_wellFormed
        (literalCellForestCode_wellFormed requests)
        ((graphSignalTypedSites graph).take (southCount graph + i.val)))).SameCycle
      (current.val.rotation (Fin.cast current.property.symm site.1))
      (current.val.rotation (Fin.cast current.property.symm site.2)) := by
  let requests := graphHalfMatrixScheduleProgram.run graph
  let pair := eastPairAt graph i
  let row := pair.1.1
  let column := pair.1.2
  let entry := eastEntryAt graph i
  let boundary := FixedDartMap.boundaryPermFold
    (boundaryShift requests.length)
    ((graphSignalBoundaryPacket graph).take
      (southCount graph + i.val))
  let word := physicalActiveWord graph hbase row column
  let east := targetBoundary graph hbase (.east row column)
  let west := targetBoundary graph hbase (.west row (column + 1))
  have hpair : pair ∈ eastJoins graph.vertexCount :=
    List.getElem_mem _
  have heast := eastJoins_second_eq_east graph.vertexCount pair hpair
  have hrequest : ((row, column), (row, column + 1)) ∈
      eastJoins graph.vertexCount := by
    have hpair' :
        (pair.1, NumberedThreeColouringHalfMatrixGlueSchedule.east pair.1) ∈
        eastJoins graph.vertexCount := by
      convert hpair using 1
      exact Prod.ext rfl heast.symm
    simpa only [row, column,
      NumberedThreeColouringHalfMatrixGlueSchedule.east] using hpair'
  have hrow : row < graph.vertexCount :=
    ((eastJoins_mem_iff graph.vertexCount row column).mp hrequest).2
  have hsplice := physicalActiveWord_sameGap_splice
    graph hbase row column hrow hgap
  have hword : word = east ::
      (sourceRemainder graph.vertexCount row column ++
        lowerTail graph.vertexCount row column ++
        higherTail graph.vertexCount row (column + 1)).map
          (targetBoundary graph hbase) ++
      (partialColumn graph.vertexCount row (column + 1)).map
          (targetBoundary graph hbase) ++ [west] := by
    simpa only [word, east, west, List.singleton_append,
      List.map_append] using hsplice.1
  have heastMem : east ∈ word := by rw [hword]; simp
  have hwestMem : west ∈ word := by rw [hword]; simp
  have hnodup : word.Nodup :=
    physicalActiveWord_nodup graph hbase row column (Nat.le_of_lt hgap)
  have hlength : 2 ≤ word.length := by
    rw [hword]
    simp only [List.length_cons, List.length_append,
      List.length_map]
    omega
  have hsame : boundary.SameCycle east west :=
    hactive.formPerm_sameCycle boundary word hnodup
      hlength east west heastMem hwestMem
  have hlabels := eastEntryAt_targetLabels graph hbase i
  change entry.2.1 = east ∧ entry.2.2 = west at hlabels
  have hface := graphSignalBoundaryPacket_prefix_sameFace_of_sameCycle
    graph (southCount graph + i.val) entry.2.1 entry.2.2
    (by simpa only [hlabels.1, hlabels.2] using hsame)
  let index : Fin (graphSignalBoundaryPacket graph).length :=
    ⟨southCount graph + i.val, by
      simp [graphSignalBoundaryPacket,
        graphSouthBoundaryPacket_length,
        graphEastBoundaryPacket_length]⟩
  have hrot := graphSignalBoundaryPacket_prefix_rotationTargets graph index
  dsimp only at hrot
  have hentry : (graphSignalBoundaryPacket graph)[index.val] = entry := by
    simpa only [index, entry] using
      graphSignalBoundaryPacket_east_getElem graph i
  rw [hentry] at hrot
  let state := graphSignalInitialMap graph
  let current := state.joinFold
    ((graphSignalTypedSites graph).take (southCount graph + i.val))
  have hrotFirst := congrArg (Fin.cast current.property.symm) hrot.1
  have hrotSecond := congrArg (Fin.cast current.property.symm) hrot.2
  simp only [FixedDartMap.rotationTarget, Fin.cast_cast] at hrotFirst hrotSecond
  dsimp only at hface
  rw [← hrotFirst, ← hrotSecond] at hface
  exact hface

end Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram
