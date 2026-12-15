module

public import Undec.Core.Holant.Problem.NumberedThreeColouringEastPrefixFaceStep
public import Undec.Core.Holant.Source.PermutationMarkedClosedRegionSwap

/-!
# Column cuts in the south-joined compact boundary

The initial 24-position face successor stays in each crossing block.
Every physical south join links two blocks of the same grid column.
Consequently the compact face permutation after the entire south
packet preserves every cut by the grid-column coordinate.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram

open Equiv Equiv.Perm
open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHalfMatrixGlueSchedule
open NumberedThreeColouringPhysicalSignalJoinProgram
open NumberedThreeColouringEastActiveWord

def southBoundaryColumnCut
    (graph : NumberedThreeColouringGraph)
    (gap : ℕ) (point : SouthBoundary graph) : Prop :=
  (graphHalfMatrixScheduleProgram.run graph)[point.1.val].1.2 ≤ gap

theorem southBoundaryColumnCut_shift
    (graph : NumberedThreeColouringGraph)
    (gap : ℕ) (point : SouthBoundary graph) :
    southBoundaryColumnCut graph gap
      (boundaryShift (graphHalfMatrixScheduleProgram.run graph).length
        point) ↔
      southBoundaryColumnCut graph gap point := by
  simp [southBoundaryColumnCut, boundaryShift]

theorem southEntryAt_sameColumnCut
    (graph : NumberedThreeColouringGraph)
    (gap : ℕ)
    (i : Fin (southJoins graph.vertexCount).length) :
    southBoundaryColumnCut graph gap (southEntryAt graph i).2.1 ↔
      southBoundaryColumnCut graph gap (southEntryAt graph i).2.2 := by
  let pair := southPairAt graph i
  have hcells := southEntryAt_cells graph i
  change (graphHalfMatrixScheduleProgram.run graph)[(southEntryAt graph i).2.1.1.val].1 =
      pair.1 ∧
    (graphHalfMatrixScheduleProgram.run graph)[(southEntryAt graph i).2.2.1.val].1 =
      pair.2 at hcells
  have hpair : pair ∈ southJoins graph.vertexCount := List.getElem_mem _
  have hsouth := southJoins_second_eq_south graph.vertexCount pair hpair
  simp only [southBoundaryColumnCut, hcells.1, hcells.2, hsouth,
    south]

theorem graphSouthBoundaryPacket_sameColumnCut
    (graph : NumberedThreeColouringGraph) (gap : ℕ) :
    ∀ entry ∈ graphSouthBoundaryPacket graph,
      southBoundaryColumnCut graph gap entry.2.1 ↔
        southBoundaryColumnCut graph gap entry.2.2 := by
  intro entry hentry
  obtain ⟨i, _, rfl⟩ := List.mem_ofFn.mp hentry
  exact southEntryAt_sameColumnCut graph gap i

theorem graphSouthBoundaryPacket_preservesColumnCut
    (graph : NumberedThreeColouringGraph) (gap : ℕ) :
    let requests := graphHalfMatrixScheduleProgram.run graph
    let boundary := FixedDartMap.boundaryPermFold
      (boundaryShift requests.length) (graphSouthBoundaryPacket graph)
    ∀ point : SouthBoundary graph,
      southBoundaryColumnCut graph gap (boundary point) ↔
        southBoundaryColumnCut graph gap point := by
  let requests := graphHalfMatrixScheduleProgram.run graph
  let packet := graphSouthBoundaryPacket graph
  let predicate := southBoundaryColumnCut graph gap
  have hpair : ∀ labels ∈ packet.map Prod.snd,
      predicate labels.1 ↔ predicate labels.2 := by
    intro labels hlabels
    obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp hlabels
    exact graphSouthBoundaryPacket_sameColumnCut graph gap entry hentry
  have hpreserve := swapFold_preserves_predicate
    (boundaryShift requests.length) (packet.map Prod.snd)
    predicate (southBoundaryColumnCut_shift graph gap) hpair
  change ∀ point : SouthBoundary graph,
    predicate (FixedDartMap.boundaryPermFold
      (boundaryShift requests.length) packet point) ↔ predicate point
  rw [FixedDartMap.boundaryPermFold_eq_swapFoldFrom]
  exact hpreserve

theorem eastEntryAt_columnCut
    (graph : NumberedThreeColouringGraph)
    (gap : ℕ)
    (i : Fin (eastJoins graph.vertexCount).length) :
    (southBoundaryColumnCut graph gap (eastEntryAt graph i).2.1 ↔
      (eastPairAt graph i).1.2 ≤ gap) ∧
    (southBoundaryColumnCut graph gap (eastEntryAt graph i).2.2 ↔
      (eastPairAt graph i).1.2 + 1 ≤ gap) := by
  let pair := eastPairAt graph i
  have hcells := eastEntryAt_cells graph i
  change (graphHalfMatrixScheduleProgram.run graph)[(eastEntryAt graph i).2.1.1.val].1 =
      pair.1 ∧
    (graphHalfMatrixScheduleProgram.run graph)[(eastEntryAt graph i).2.2.1.val].1 =
      pair.2 at hcells
  have hpair : pair ∈ eastJoins graph.vertexCount := List.getElem_mem _
  have heast := eastJoins_second_eq_east graph.vertexCount pair hpair
  constructor
  · simp only [southBoundaryColumnCut, hcells.1, pair]
  · simp only [southBoundaryColumnCut, hcells.2, heast, east, pair]

theorem graphEastBoundaryPacket_earlierWithinColumnCut
    (graph : NumberedThreeColouringGraph)
    (i : Fin (eastJoins graph.vertexCount).length)
    (hminimal : (eastPairAt graph i).1.1 =
      (eastPairAt graph i).1.2 + 2) :
    ∀ entry ∈ (graphEastBoundaryPacket graph).take i.val,
      southBoundaryColumnCut graph (eastPairAt graph i).1.2 entry.2.1 ∧
      southBoundaryColumnCut graph (eastPairAt graph i).1.2 entry.2.2 := by
  intro entry hentry
  obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hentry
  have hjlt : j < i.val := by
    have hlength : ((graphEastBoundaryPacket graph).take i.val).length =
        min i.val (graphEastBoundaryPacket graph).length :=
      List.length_take
    omega
  have hjfull : j < (graphEastBoundaryPacket graph).length := by
    have hlength : ((graphEastBoundaryPacket graph).take i.val).length =
        min i.val (graphEastBoundaryPacket graph).length :=
      List.length_take
    omega
  let earlier : Fin (eastJoins graph.vertexCount).length :=
    ⟨j, by rw [← graphEastBoundaryPacket_length graph]; exact hjfull⟩
  have hentryEq : entry = eastEntryAt graph earlier := by
    have hget : (graphEastBoundaryPacket graph)[j]'hjfull = entry := by
      simpa only [List.getElem_take] using heq
    exact hget.symm.trans
      (graphEastBoundaryPacket_getElem graph earlier)
  rw [hentryEq]
  have hcolumn : (eastPairAt graph earlier).1.2 <
      (eastPairAt graph i).1.2 :=
    eastJoins_earlier_column_lt_of_minimal graph.vertexCount
      earlier i hjlt hminimal
  have hcut := eastEntryAt_columnCut graph
    (eastPairAt graph i).1.2 earlier
  exact ⟨hcut.1.mpr (by omega), hcut.2.mpr (by omega)⟩

theorem southBoundaryColumnCut_targetBoundary_valid
    (graph : NumberedThreeColouringGraph)
    (hbase : 2 ≤ graph.vertexCount)
    (gap : ℕ) (target : Target)
    (hvalid : validTarget graph target) :
    southBoundaryColumnCut graph gap
      (targetBoundary graph hbase target) ↔
      target.column ≤ gap := by
  cases target with
  | east row column =>
      rw [targetBoundary_east_valid graph hbase row column hvalid]
      simp only [southBoundaryColumnCut,
        crossingIndex_coordinate graph row column hvalid]
      rfl
  | west row column =>
      rw [targetBoundary_west_valid graph hbase row column hvalid]
      simp only [southBoundaryColumnCut,
        crossingIndex_coordinate graph row column hvalid]
      rfl

theorem newColumnWord_mem_column
    (n row : ℕ) (target : Target)
    (hmem : target ∈ newColumnWord n row) :
    target.column = row - 1 := by
  rcases List.mem_append.mp hmem with heast | hwest
  · exact eastRun_mem_column n (row + 1) (row - 1)
      target heast
  · exact westRun_mem_column n row (row - 1)
      target hwest

theorem physicalNewColumnWord_outsideColumnCut
    (graph : NumberedThreeColouringGraph)
    (hbase : 2 ≤ graph.vertexCount)
    (row gap : ℕ)
    (hrow : 2 ≤ row)
    (hlast : gap + 2 = row)
    (point : SouthBoundary graph)
    (hmem : point ∈ physicalNewColumnWord graph hbase row) :
    ¬southBoundaryColumnCut graph gap point := by
  obtain ⟨target, htarget, rfl⟩ := List.mem_map.mp hmem
  have hvalid := newColumnWord_validTarget graph row hrow
    target htarget
  have hcol := newColumnWord_mem_column graph.vertexCount
    row target htarget
  have hcut := southBoundaryColumnCut_targetBoundary_valid
    graph hbase gap target hvalid
  intro hpoint
  have hle := hcut.mp hpoint
  omega

end Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram
