module

public import Undec.Core.Holant.Problem.NumberedThreeColouringSignalBoundaryPrefix
public import Undec.Core.Holant.Problem.NumberedThreeColouringEastPacketComponent
public import Undec.Core.Holant.Problem.NumberedThreeColouringSouthTargetEmbedding

/-!
# The first east join separates two compact boundary faces

The checked component cut concerns the current literal map. The
compact boundary permutation has the same face steps on all its
embedded darts, and the fresh physical corners retain their stated
rotation targets. Hence the two compact target labels at a minimal-row
east request cannot be in one compact face cycle.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram

set_option maxHeartbeats 2000000

open Equiv Equiv.Perm
open Undec.Core.Holant.Source
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHalfMatrixGlueSchedule
open NumberedThreeColouringPhysicalDisjointTablesProgram
open NumberedThreeColouringPhysicalSignalJoinProgram

theorem eastEntryAt_targetLabels
    (graph : NumberedThreeColouringGraph)
    (hbase : 2 ≤ graph.vertexCount)
    (i : Fin (eastJoins graph.vertexCount).length) :
    let pair := eastPairAt graph i
    let entry := eastEntryAt graph i
    entry.2.1 = targetBoundary graph hbase
      (.east pair.1.1 pair.1.2) ∧
    entry.2.2 = targetBoundary graph hbase
      (.west pair.1.1 (pair.1.2 + 1)) := by
  let pair := eastPairAt graph i
  let entry := eastEntryAt graph i
  let row := pair.1.1
  let column := pair.1.2
  have hpair : pair ∈ eastJoins graph.vertexCount :=
    List.getElem_mem _
  have heast : pair.2 = east pair.1 :=
    eastJoins_second_eq_east graph.vertexCount pair hpair
  have hrequest : ((row, column), (row, column + 1)) ∈
      eastJoins graph.vertexCount := by
    have hpair' : (pair.1, east pair.1) ∈
        eastJoins graph.vertexCount := by
      convert hpair using 1
      exact Prod.ext rfl heast.symm
    simpa only [row, column, east] using hpair'
  have hvalid := (eastJoins_mem_iff graph.vertexCount
    row column).mp hrequest
  have hcells := eastEntryAt_cells graph i
  change (graphHalfMatrixScheduleProgram.run graph)[entry.2.1.1.val].1 =
      pair.1 ∧
    (graphHalfMatrixScheduleProgram.run graph)[entry.2.2.1.val].1 =
      pair.2 at hcells
  have hfirst : entry.2.1.1 = crossingIndex graph row column
      ⟨by omega, hvalid.2⟩ :=
    crossingIndex_unique graph row column
      ⟨by omega, hvalid.2⟩ entry.2.1.1
      (by simpa only [row, column, pair] using hcells.1)
  have hsecond : entry.2.2.1 =
      crossingIndex graph row (column + 1) hvalid :=
    crossingIndex_unique graph row (column + 1)
      hvalid entry.2.2.1
      (by simpa only [row, column, pair, heast, east] using hcells.2)
  constructor
  · rw [targetBoundary_east_valid graph hbase row column
      ⟨by omega, hvalid.2⟩]
    exact Prod.ext hfirst rfl
  · rw [targetBoundary_west_valid graph hbase row (column + 1)
      hvalid]
    exact Prod.ext hsecond rfl

local notation:max "southCount" graph:arg =>
  List.length (southJoins (NumberedThreeColouringGraph.vertexCount graph))

local notation:max "eastCount" graph:arg =>
  List.length (eastJoins (NumberedThreeColouringGraph.vertexCount graph))

private theorem graphSignalBoundaryPacket_length
    (graph : NumberedThreeColouringGraph) :
    (graphSignalBoundaryPacket graph).length =
      southCount graph + eastCount graph := by
  simp [graphSignalBoundaryPacket, graphSouthBoundaryPacket_length,
    graphEastBoundaryPacket_length]

theorem graphSignalBoundaryPacket_east_getElem
    (graph : NumberedThreeColouringGraph)
    (i : Fin (eastCount graph)) :
    (graphSignalBoundaryPacket graph)[southCount graph + i.val]'(by
      rw [graphSignalBoundaryPacket_length]
      omega) = eastEntryAt graph i := by
  simp only [graphSignalBoundaryPacket]
  rw [List.getElem_append_right (by
    simp only [graphSouthBoundaryPacket_length]
    omega)]
  simpa only [graphSouthBoundaryPacket_length, Nat.add_sub_cancel_left]
    using graphEastBoundaryPacket_getElem graph i

theorem graphSignalBoundaryPacket_prefix_rotationTargets
    (graph : NumberedThreeColouringGraph)
    (index : Fin (graphSignalBoundaryPacket graph).length) :
    let requests := graphHalfMatrixScheduleProgram.run graph
    let packet := graphSignalBoundaryPacket graph
    let entry := packet[index.val]
    let current := (graphSignalInitialMap graph).joinFold
      ((graphSignalTypedSites graph).take index.val)
    current.rotationTarget entry.1.1 =
      crossingOuterDart requests entry.2.1.1 entry.2.1.2 ∧
    current.rotationTarget entry.1.2 =
      crossingOuterDart requests entry.2.2.1 entry.2.2.2 := by
  let requests := graphHalfMatrixScheduleProgram.run graph
  let packet := graphSignalBoundaryPacket graph
  let entry := packet[index.val]
  let state := graphSignalInitialMap graph
  let prior := packet.take index.val
  have hpriorSites : prior.map Prod.fst =
      (graphSignalTypedSites graph).take index.val :=
    graphSignalBoundaryPacket_prefix_sites graph index.val
  have hpriorFresh : ∀ item ∈ prior,
      entry.1.1 ≠ item.1.1 ∧ entry.1.1 ≠ item.1.2 ∧
      entry.1.2 ≠ item.1.1 ∧ entry.1.2 ≠ item.1.2 := by
    intro item hitem
    obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hitem
    have hjlt : j < index.val := by
      have hlength : prior.length = min index.val packet.length :=
        List.length_take
      omega
    have hpair := (List.pairwise_iff_getElem.mp
      (graphSignalBoundaryPacket_fresh graph))
        j index.val (by omega) index.isLt hjlt
    have hitemEq : packet[j] = item := by
      simpa only [prior, List.getElem_take] using heq
    change FixedDartMap.LabeledPacketFresh item entry
    rw [← hitemEq]
    exact hpair
  have hfirstFresh : ∀ site ∈ prior.map Prod.fst,
      entry.1.1 ≠ site.1 ∧ entry.1.1 ≠ site.2 := by
    intro site hsite
    obtain ⟨item, hitem, rfl⟩ := List.mem_map.mp hsite
    exact ⟨(hpriorFresh item hitem).1,
      (hpriorFresh item hitem).2.1⟩
  have hsecondFresh : ∀ site ∈ prior.map Prod.fst,
      entry.1.2 ≠ site.1 ∧ entry.1.2 ≠ site.2 := by
    intro site hsite
    obtain ⟨item, hitem, rfl⟩ := List.mem_map.mp hsite
    exact ⟨(hpriorFresh item hitem).2.2.1,
      (hpriorFresh item hitem).2.2.2⟩
  have hfirst := state.joinFold_rotationTarget_of_fresh
    (literalCellForestCode_wellFormed requests)
    (prior.map Prod.fst) entry.1.1 hfirstFresh
  have hsecond := state.joinFold_rotationTarget_of_fresh
    (literalCellForestCode_wellFormed requests)
    (prior.map Prod.fst) entry.1.2 hsecondFresh
  rw [hpriorSites] at hfirst hsecond
  have hinitial := graphSignalBoundaryPacket_initialTargets
    graph entry (List.getElem_mem _)
  exact ⟨hfirst.trans hinitial.1, hsecond.trans hinitial.2⟩

/-- One compact face cycle at any signal-prefix stage would be one
face cycle of the actual physical map, at the embedded boundary darts. -/
theorem graphSignalBoundaryPacket_prefix_sameFace_of_sameCycle
    (graph : NumberedThreeColouringGraph)
    (count : ℕ) (first second : SouthBoundary graph)
    (hcycle : (FixedDartMap.boundaryPermFold
      (boundaryShift (graphHalfMatrixScheduleProgram.run graph).length)
      ((graphSignalBoundaryPacket graph).take count)).SameCycle first second) :
    let requests := graphHalfMatrixScheduleProgram.run graph
    let state := graphSignalInitialMap graph
    let current := state.joinFold
      ((graphSignalTypedSites graph).take count)
    (current.val.facePermutation
      (state.joinFold_wellFormed
        (literalCellForestCode_wellFormed requests)
        ((graphSignalTypedSites graph).take count))).SameCycle
      (Fin.cast current.property.symm
        (crossingOuterDart requests first.1 first.2))
      (Fin.cast current.property.symm
        (crossingOuterDart requests second.1 second.2)) := by
  let requests := graphHalfMatrixScheduleProgram.run graph
  let embed : SouthBoundary graph → SouthDart graph :=
    fun point => crossingOuterDart requests point.1 point.2
  let boundary := FixedDartMap.boundaryPermFold
    (boundaryShift requests.length)
    ((graphSignalBoundaryPacket graph).take count)
  obtain ⟨walk, hwalk⟩ := hcycle.exists_nat_pow_eq
  have hstep : ∀ point,
      (graphSignalInitialMap graph).faceStep (embed point) =
        embed (boundaryShift requests.length point) := by
    intro point
    exact literalCellForestCode_boundaryShift requests point
  have hwalk' : ((FixedDartMap.boundaryStepFold
      (fun point => boundaryShift requests.length point)
      ((graphSignalBoundaryPacket graph).take count))^[walk]) first =
      second := by
    have heq : FixedDartMap.boundaryStepFold
        (fun point => boundaryShift requests.length point)
        ((graphSignalBoundaryPacket graph).take count) =
          fun point => boundary point := by
      funext point
      exact (FixedDartMap.boundaryPermFold_apply
        (boundaryShift requests.length)
        ((graphSignalBoundaryPacket graph).take count) point).symm
    rw [heq]
    simpa only [Equiv.Perm.iterate_eq_pow] using hwalk
  have hface := FixedDartMap.joinFold_sameFace_of_boundaryWalk
    (graphSignalInitialMap graph)
    (literalCellForestCode_wellFormed requests)
    embed (crossingOuterDart_injective requests)
    (fun point => boundaryShift requests.length point) hstep
    ((graphSignalBoundaryPacket graph).take count)
    (graphSignalBoundaryPacket_prefix_labeled graph count)
    first second walk hwalk'
  rw [graphSignalBoundaryPacket_prefix_sites graph count] at hface
  exact hface

/-- At a minimal-row east request, the two exact E/W labels of the
fresh site are in different compact face cycles after the entire
south packet and every preceding east request. -/
theorem graphEastFirstSignal_compactDifferentCycles
    (graph : NumberedThreeColouringGraph)
    (i : Fin (eastCount graph))
    (hminimal : (eastJoins graph.vertexCount)[i.val].1.1 =
      (eastJoins graph.vertexCount)[i.val].1.2 + 2) :
    let requests := graphHalfMatrixScheduleProgram.run graph
    let boundary := FixedDartMap.boundaryPermFold
      (boundaryShift requests.length)
      ((graphSignalBoundaryPacket graph).take (southCount graph + i.val))
    let entry := eastEntryAt graph i
    ¬boundary.SameCycle entry.2.1 entry.2.2 := by
  let requests := graphHalfMatrixScheduleProgram.run graph
  let state := graphSignalInitialMap graph
  let count := southCount graph + i.val
  let entry := eastEntryAt graph i
  let current := state.joinFold ((graphSignalTypedSites graph).take count)
  let boundary := FixedDartMap.boundaryPermFold
    (boundaryShift requests.length)
    ((graphSignalBoundaryPacket graph).take count)
  let index : Fin (graphSignalBoundaryPacket graph).length :=
    ⟨count, by rw [graphSignalBoundaryPacket_length]; dsimp [count]; omega⟩
  have hrot := graphSignalBoundaryPacket_prefix_rotationTargets
    graph index
  have hentry :
      (graphSignalBoundaryPacket graph)[index.val] = entry := by
    simpa only [index, count, entry] using
      graphSignalBoundaryPacket_east_getElem graph i
  dsimp only at hrot
  rw [hentry] at hrot
  have hcross := graphEastFirstSignal_pointwiseCrossComponent
    graph i hminimal
  have hsite :
      (graphSignalTypedSites graph)[count]'(by
        have hlength := congrArg List.length
          (graphSignalBoundaryPacket_sites graph)
        simp only [List.length_map] at hlength
        have hcount : count < (graphSignalBoundaryPacket graph).length :=
          index.isLt
        omega) = entry.1 := by
    rfl
  change ¬boundary.SameCycle entry.2.1 entry.2.2
  intro hcycle
  have hface := graphSignalBoundaryPacket_prefix_sameFace_of_sameCycle
    graph count entry.2.1 entry.2.2 hcycle
  have hconnected := current.val.componentConnected_of_faceSameCycle
    (state.joinFold_wellFormed
      (literalCellForestCode_wellFormed requests)
      ((graphSignalTypedSites graph).take count))
    (Fin.cast current.property.symm
      (crossingOuterDart requests entry.2.1.1 entry.2.1.2))
    (Fin.cast current.property.symm
      (crossingOuterDart requests entry.2.2.1 entry.2.2.2))
    hface
  have hrotFirst := congrArg (Fin.cast current.property.symm) hrot.1
  have hrotSecond := congrArg (Fin.cast current.property.symm) hrot.2
  simp only [FixedDartMap.rotationTarget, Fin.cast_cast] at hrotFirst hrotSecond
  rw [← hrotFirst, ← hrotSecond] at hconnected
  rw [hsite] at hcross
  exact hcross hconnected

end Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram
