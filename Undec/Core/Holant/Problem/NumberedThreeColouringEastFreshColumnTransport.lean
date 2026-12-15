module

public import Undec.Core.Holant.Problem.NumberedThreeColouringSouthFreshColumnPresentation
public import Undec.Core.Holant.Source.PermutationMarkedClosedRegionSwap

/-!
# Fresh-column returns survive earlier east joins

Before the first east request across a given column gap, all earlier
east output swaps are on the smaller-column side of that gap. The
south-joined compact face permutation preserves the opposite side.
The exact fresh-column first-return word is therefore unchanged.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram

set_option maxHeartbeats 2000000

open Equiv Equiv.Perm
open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHalfMatrixGlueSchedule
open NumberedThreeColouringPhysicalSignalJoinProgram

theorem graphSignalBoundaryPacket_take_eastPrefix
    (graph : NumberedThreeColouringGraph)
    (count : ℕ) :
    (graphSignalBoundaryPacket graph).take
      ((southJoins graph.vertexCount).length + count) =
        graphSouthBoundaryPacket graph ++
          (graphEastBoundaryPacket graph).take count := by
  simp only [graphSignalBoundaryPacket]
  rw [List.take_append]
  simp [graphSouthBoundaryPacket_length]

theorem graphEastFirstSignal_freshColumn_firstReturn
    (graph : NumberedThreeColouringGraph)
    (hbase : 2 ≤ graph.vertexCount)
    (i : Fin (eastJoins graph.vertexCount).length)
    (hminimal : (eastPairAt graph i).1.1 =
      (eastPairAt graph i).1.2 + 2) :
    let requests := graphHalfMatrixScheduleProgram.run graph
    let boundary := FixedDartMap.boundaryPermFold
      (boundaryShift requests.length)
      ((graphSignalBoundaryPacket graph).take
        ((southJoins graph.vertexCount).length + i.val))
    FirstReturnOnMarked boundary
      {point | point ∈ physicalNewColumnWord graph hbase
        (eastPairAt graph i).1.1}
      (List.formPerm (physicalNewColumnWord graph hbase
        (eastPairAt graph i).1.1)) := by
  let requests := graphHalfMatrixScheduleProgram.run graph
  let row := (eastPairAt graph i).1.1
  let gap := (eastPairAt graph i).1.2
  let fresh := physicalNewColumnWord graph hbase row
  let south := graphSouthBoundaryPacket graph
  let eastPacket := (graphEastBoundaryPacket graph).take i.val
  let southBoundary := FixedDartMap.boundaryPermFold
    (boundaryShift requests.length) south
  let region : Set (SouthBoundary graph) :=
    {point | ¬southBoundaryColumnCut graph gap point}
  have hpair : eastPairAt graph i ∈ eastJoins graph.vertexCount :=
    List.getElem_mem _
  have heast := eastJoins_second_eq_east graph.vertexCount
    (eastPairAt graph i) hpair
  have hrequest : ((row, gap), (row, gap + 1)) ∈
      eastJoins graph.vertexCount := by
    have hpair' : ((eastPairAt graph i).1,
        NumberedThreeColouringHalfMatrixGlueSchedule.east
          (eastPairAt graph i).1) ∈
        eastJoins graph.vertexCount := by
      convert hpair using 1
      exact Prod.ext rfl heast.symm
    simpa only [row, gap,
      NumberedThreeColouringHalfMatrixGlueSchedule.east] using hpair'
  have hrow : row < graph.vertexCount :=
    ((eastJoins_mem_iff graph.vertexCount row gap).mp hrequest).2
  have hrowMin : 2 ≤ row := by omega
  have hinitial := graphSouthBoundaryPacket_freshColumn_firstReturn
    graph hbase row hrowMin hrow
  have hclosed : ∀ point ∈ region,
      southBoundary point ∈ region := by
    intro point hpoint
    have hpres := graphSouthBoundaryPacket_preservesColumnCut
      graph gap point
    exact fun hcut => hpoint (hpres.mp hcut)
  have hmarked : {point | point ∈ fresh} ⊆ region := by
    intro point hpoint
    exact physicalNewColumnWord_outsideColumnCut
      graph hbase row gap hrowMin hminimal.symm point hpoint
  have houtside : ∀ labels ∈ eastPacket.map Prod.snd,
      labels.1 ∉ region ∧ labels.2 ∉ region := by
    intro labels hlabels
    obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp hlabels
    have hwithin := graphEastBoundaryPacket_earlierWithinColumnCut
      graph i hminimal entry hentry
    exact ⟨fun h => h hwithin.1, fun h => h hwithin.2⟩
  have htransport := FirstReturnOnMarked.swapFold_outside_closed_region
    southBoundary (List.formPerm fresh)
    {point | point ∈ fresh} region
    (eastPacket.map Prod.snd) hclosed hmarked houtside hinitial
  have htransport' : FirstReturnOnMarked
      (FixedDartMap.boundaryPermFold southBoundary eastPacket)
      {point | point ∈ fresh} (List.formPerm fresh) := by
    rw [FixedDartMap.boundaryPermFold_eq_swapFoldFrom]
    exact htransport
  change FirstReturnOnMarked
    (FixedDartMap.boundaryPermFold (boundaryShift requests.length)
      ((graphSignalBoundaryPacket graph).take
        ((southJoins graph.vertexCount).length + i.val)))
    {point | point ∈ fresh} (List.formPerm fresh)
  rw [graphSignalBoundaryPacket_take_eastPrefix]
  change FirstReturnOnMarked
    (FixedDartMap.boundaryPermFold (boundaryShift requests.length)
      (south ++ eastPacket))
    {point | point ∈ fresh} (List.formPerm fresh)
  simp only [FixedDartMap.boundaryPermFold, List.foldl_append] at htransport' ⊢
  exact htransport'

/-- At every first east request across a column gap, the checked
cycle separation and the proved fresh-column return presentation
leave only the current active-word presentation as a premise for
the exact row-ending update. -/
theorem graphEastFirstSignal_lastGap_firstReturnUpdate_of_active
    (graph : NumberedThreeColouringGraph)
    (hbase : 2 ≤ graph.vertexCount)
    (i : Fin (eastJoins graph.vertexCount).length)
    (hminimal : (eastPairAt graph i).1.1 =
      (eastPairAt graph i).1.2 + 2)
    (hactive :
      let requests := graphHalfMatrixScheduleProgram.run graph
      let boundary := FixedDartMap.boundaryPermFold
        (boundaryShift requests.length)
        ((graphSignalBoundaryPacket graph).take
          ((southJoins graph.vertexCount).length + i.val))
      FirstReturnOnMarked boundary
        {point | point ∈ physicalActiveWord graph hbase
          (eastPairAt graph i).1.1 (eastPairAt graph i).1.2}
        (List.formPerm (physicalActiveWord graph hbase
          (eastPairAt graph i).1.1 (eastPairAt graph i).1.2))) :
    let requests := graphHalfMatrixScheduleProgram.run graph
    let boundary := FixedDartMap.boundaryPermFold
      (boundaryShift requests.length)
      ((graphSignalBoundaryPacket graph).take
        ((southJoins graph.vertexCount).length + i.val))
    let row := (eastPairAt graph i).1.1
    let column := (eastPairAt graph i).1.2
    let east := targetBoundary graph hbase (.east row column)
    let west := targetBoundary graph hbase (.west row (column + 1))
    FirstReturnOnMarked (swap east west * boundary)
      {point | point ∈ physicalActiveWord graph hbase (row + 1) 0}
      (List.formPerm (physicalActiveWord graph hbase (row + 1) 0)) := by
  exact graphEastFirstSignal_lastGap_firstReturnUpdate
    graph hbase i hminimal hactive
      (graphEastFirstSignal_freshColumn_firstReturn
        graph hbase i hminimal)

end Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram
