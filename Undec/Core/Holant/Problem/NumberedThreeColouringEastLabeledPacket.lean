module

public import Undec.Core.Holant.Problem.NumberedThreeColouringEastBoundaryLabels
public import Undec.Core.Holant.Problem.NumberedThreeColouringSouthLabeledPacket
public import Undec.Core.Holant.Problem.NumberedThreeColouringEastPacketComponent

/-!
# Actual graph-indexed labeled east packet

Every source-paid east site carries the exact E/W compact boundary
labels of its two crossing blocks. The packet retains the source
order and the actual typed physical sites after the south prefix.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

open Undec.Core.Holant.Source
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHalfMatrixGlueSchedule
open NumberedThreeColouringPhysicalDisjointTablesProgram
open NumberedThreeColouringPhysicalSignalJoinProgram

local notation:max "southCount" graph:arg =>
  List.length (southJoins (NumberedThreeColouringGraph.vertexCount graph))

noncomputable def eastSiteAt
    (graph : NumberedThreeColouringGraph)
    (index : Fin (eastJoins graph.vertexCount).length) :
    SouthDart graph × SouthDart graph :=
  (graphSignalTypedSites graph)[southCount graph + index.val]'(by
    have h : (graphSignalTypedSites graph).length =
        (southJoins graph.vertexCount).length +
          (eastJoins graph.vertexCount).length := by
      simpa using graphSignalTypedSites_length graph
    omega)

def eastPairAt
    (graph : NumberedThreeColouringGraph)
    (index : Fin (eastJoins graph.vertexCount).length) :
    (ℕ × ℕ) × (ℕ × ℕ) :=
  (eastJoins graph.vertexCount)[index.val]

theorem eastSiteAt_values
    (graph : NumberedThreeColouringGraph)
    (index : Fin (eastJoins graph.vertexCount).length) :
    ((eastSiteAt graph index).1.val,
      (eastSiteAt graph index).2.val) =
        graphSignalRequestSite graph
          (false, eastPairAt graph index) := by
  have h := typed_east_site_values graph index
  exact Prod.ext h.1 h.2

/-- Certified cell indices at the ends of an east join. -/
@[no_expose]
noncomputable def eastIndexWitness
    (graph : NumberedThreeColouringGraph)
    (index : Fin (eastJoins graph.vertexCount).length) :
    { indices : Fin (graphHalfMatrixScheduleProgram.run graph).length ×
        Fin (graphHalfMatrixScheduleProgram.run graph).length //
      let requests := graphHalfMatrixScheduleProgram.run graph
      let pair := eastPairAt graph index
      let site := eastSiteAt graph index
      requests[indices.1.val].1 = pair.1 ∧
      requests[indices.2.val].1 = pair.2 ∧
      site.1 = crossingSignalCorner requests indices.1 2 ∧
      site.2 = crossingSignalCorner requests indices.2 0 ∧
      (literalCellForestCode requests).rotation site.1 =
        crossingOuterDart requests indices.1
          (crossingSignalPosition 2) ∧
      (literalCellForestCode requests).rotation site.2 =
        crossingOuterDart requests indices.2
          (crossingSignalPosition 0) } := by
  classical
  let pair := eastPairAt graph index
  let site := eastSiteAt graph index
  have hpair : pair ∈ eastJoins graph.vertexCount :=
    List.getElem_mem _
  let h := eastRequest_site_boundaryLabels graph pair.1 pair.2
    hpair site (eastSiteAt_values graph index)
  let firstIndex := Classical.choose h
  let secondIndex := Classical.choose (Classical.choose_spec h)
  have hspec := Classical.choose_spec
    (Classical.choose_spec h)
  exact ⟨(firstIndex, secondIndex), hspec⟩

noncomputable def eastLabelAt
    (graph : NumberedThreeColouringGraph)
    (index : Fin (eastJoins graph.vertexCount).length) :
    SouthBoundary graph × SouthBoundary graph :=
  (((eastIndexWitness graph index).val.1,
      crossingSignalPosition 2),
    ((eastIndexWitness graph index).val.2,
      crossingSignalPosition 0))

noncomputable def eastEntryAt
    (graph : NumberedThreeColouringGraph)
    (index : Fin (eastJoins graph.vertexCount).length) :
    ((SouthDart graph × SouthDart graph) ×
      (SouthBoundary graph × SouthBoundary graph)) :=
  (eastSiteAt graph index, eastLabelAt graph index)

noncomputable def graphEastBoundaryPacket
    (graph : NumberedThreeColouringGraph) :
    List ((SouthDart graph × SouthDart graph) ×
      (SouthBoundary graph × SouthBoundary graph)) :=
  List.ofFn (eastEntryAt graph)

theorem graphEastBoundaryPacket_length
    (graph : NumberedThreeColouringGraph) :
    (graphEastBoundaryPacket graph).length =
      (eastJoins graph.vertexCount).length := by
  simp [graphEastBoundaryPacket]

theorem graphEastBoundaryPacket_getElem
    (graph : NumberedThreeColouringGraph)
    (index : Fin (eastJoins graph.vertexCount).length) :
    (graphEastBoundaryPacket graph)[index.val]'(by
      rw [graphEastBoundaryPacket_length]
      exact index.isLt) = eastEntryAt graph index := by
  simp [graphEastBoundaryPacket]

theorem graphEastBoundaryPacket_sites
    (graph : NumberedThreeColouringGraph) :
    (graphEastBoundaryPacket graph).map Prod.fst =
      (graphSignalTypedSites graph).drop (southCount graph) := by
  apply List.ext_getElem
  · rw [List.length_map, graphEastBoundaryPacket_length,
      List.length_drop]
    have h : (graphSignalTypedSites graph).length =
        (southJoins graph.vertexCount).length +
          (eastJoins graph.vertexCount).length := by
      simpa using graphSignalTypedSites_length graph
    omega
  · intro index hleft hright
    have hindex : index < (eastJoins graph.vertexCount).length := by
      simpa only [graphEastBoundaryPacket_length,
        List.length_map] using hleft
    let i : Fin (eastJoins graph.vertexCount).length :=
      ⟨index, hindex⟩
    rw [List.getElem_map, graphEastBoundaryPacket_getElem graph i]
    simp [i, eastEntryAt, eastSiteAt]

theorem eastEntryAt_initialTargets
    (graph : NumberedThreeColouringGraph)
    (index : Fin (eastJoins graph.vertexCount).length) :
    let requests := graphHalfMatrixScheduleProgram.run graph
    let entry := eastEntryAt graph index
    (literalCellForestCode requests).rotation entry.1.1 =
      crossingOuterDart requests entry.2.1.1 entry.2.1.2 ∧
    (literalCellForestCode requests).rotation entry.1.2 =
      crossingOuterDart requests entry.2.2.1 entry.2.2.2 := by
  exact ⟨(eastIndexWitness graph index).property.2.2.2.2.1,
    (eastIndexWitness graph index).property.2.2.2.2.2⟩

theorem graphEastBoundaryPacket_initialTargets
    (graph : NumberedThreeColouringGraph) :
    ∀ entry ∈ graphEastBoundaryPacket graph,
      let requests := graphHalfMatrixScheduleProgram.run graph
      (literalCellForestCode requests).rotation entry.1.1 =
        crossingOuterDart requests entry.2.1.1 entry.2.1.2 ∧
      (literalCellForestCode requests).rotation entry.1.2 =
        crossingOuterDart requests entry.2.2.1 entry.2.2.2 := by
  intro entry hentry
  obtain ⟨index, _, rfl⟩ := List.mem_ofFn.mp hentry
  exact eastEntryAt_initialTargets graph index

theorem eastEntryAt_cells
    (graph : NumberedThreeColouringGraph)
    (index : Fin (eastJoins graph.vertexCount).length) :
    let requests := graphHalfMatrixScheduleProgram.run graph
    let entry := eastEntryAt graph index
    requests[entry.2.1.1.val].1 = (eastPairAt graph index).1 ∧
      requests[entry.2.2.1.val].1 = (eastPairAt graph index).2 := by
  exact ⟨(eastIndexWitness graph index).property.1,
    (eastIndexWitness graph index).property.2.1⟩

theorem eastEntryAt_numericCorners
    (graph : NumberedThreeColouringGraph)
    (index : Fin (eastJoins graph.vertexCount).length) :
    let entry := eastEntryAt graph index
    entry.1.1.val = 740 * entry.2.1.1.val + 324 ∧
      entry.1.2.val = 740 * entry.2.2.1.val + 20 := by
  have hfirst := congrArg Fin.val
    (eastIndexWitness graph index).property.2.2.1
  have hsecond := congrArg Fin.val
    (eastIndexWitness graph index).property.2.2.2.1
  constructor
  · simpa [eastEntryAt, eastLabelAt, crossingSignalCorner,
      guardedCrossing_signalPredecessor] using hfirst
  · simpa [eastEntryAt, eastLabelAt, crossingSignalCorner,
      guardedCrossing_signalPredecessor] using hsecond

theorem eastEntryAt_pairwiseFresh
    (graph : NumberedThreeColouringGraph)
    (earlier later : Fin (eastJoins graph.vertexCount).length)
    (hbefore : earlier < later) :
    FixedDartMap.LabeledPacketFresh
      (eastEntryAt graph earlier) (eastEntryAt graph later) := by
  let first := eastEntryAt graph earlier
  let second := eastEntryAt graph later
  have hfirstNum := eastEntryAt_numericCorners graph earlier
  have hsecondNum := eastEntryAt_numericCorners graph later
  have hfirstCells := eastEntryAt_cells graph earlier
  have hsecondCells := eastEntryAt_cells graph later
  have horder := eastJoins_earlier_rowMajorBefore
    graph.vertexCount earlier later hbefore
  change first.1.1.val = 740 * first.2.1.1.val + 324 ∧
    first.1.2.val = 740 * first.2.2.1.val + 20 at hfirstNum
  change second.1.1.val = 740 * second.2.1.1.val + 324 ∧
    second.1.2.val = 740 * second.2.2.1.val + 20 at hsecondNum
  change rowMajorBefore (eastPairAt graph earlier).1
    (eastPairAt graph later).1 at horder
  have hsourceNe :
      (eastPairAt graph earlier).1 ≠
        (eastPairAt graph later).1 := by
    intro heq
    rcases horder with hrow | ⟨hrow, hcol⟩
    · have hrowEq := congrArg Prod.fst heq
      omega
    · have hcolEq := congrArg Prod.snd heq
      omega
  have htargetNe :
      (eastPairAt graph earlier).2 ≠
        (eastPairAt graph later).2 := by
    intro heq
    have hfirstEast := eastJoins_second_eq_east
      graph.vertexCount (eastPairAt graph earlier)
      (by simp [eastPairAt])
    have hsecondEast := eastJoins_second_eq_east
      graph.vertexCount (eastPairAt graph later)
      (by simp [eastPairAt])
    have hsourceEq : (eastPairAt graph earlier).1 =
        (eastPairAt graph later).1 := by
      rw [hfirstEast, hsecondEast] at heq
      simp only [east, Prod.mk.injEq] at heq
      apply Prod.ext
      · exact heq.1
      · omega
    exact hsourceNe hsourceEq
  have hfirstSiteNe : first.1.1 ≠ second.1.1 := by
    intro heq
    have hval := congrArg Fin.val heq
    have hindex : first.2.1.1 = second.2.1.1 := by
      apply Fin.ext
      omega
    have hcellEq := congrArg
      (fun index : Fin (graphHalfMatrixScheduleProgram.run graph).length =>
        (graphHalfMatrixScheduleProgram.run graph)[index.val].1)
      hindex
    exact hsourceNe
      (hfirstCells.1.symm.trans
        (hcellEq.trans hsecondCells.1))
  have hsecondSiteNe : first.1.2 ≠ second.1.2 := by
    intro heq
    have hval := congrArg Fin.val heq
    have hindex : first.2.2.1 = second.2.2.1 := by
      apply Fin.ext
      omega
    have hcellEq := congrArg
      (fun index : Fin (graphHalfMatrixScheduleProgram.run graph).length =>
        (graphHalfMatrixScheduleProgram.run graph)[index.val].1)
      hindex
    exact htargetNe
      (hfirstCells.2.symm.trans
        (hcellEq.trans hsecondCells.2))
  have hcrossFirst : first.1.1 ≠ second.1.2 := by
    intro heq
    have hval := congrArg Fin.val heq
    omega
  have hcrossSecond : first.1.2 ≠ second.1.1 := by
    intro heq
    have hval := congrArg Fin.val heq
    omega
  exact ⟨hfirstSiteNe.symm, hcrossSecond.symm,
    hcrossFirst.symm, hsecondSiteNe.symm⟩

theorem graphEastBoundaryPacket_fresh
    (graph : NumberedThreeColouringGraph) :
    (graphEastBoundaryPacket graph).Pairwise
      FixedDartMap.LabeledPacketFresh := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  let first : Fin (eastJoins graph.vertexCount).length :=
    ⟨i, by simpa only [graphEastBoundaryPacket_length] using hi⟩
  let second : Fin (eastJoins graph.vertexCount).length :=
    ⟨j, by simpa only [graphEastBoundaryPacket_length] using hj⟩
  simpa [graphEastBoundaryPacket, first, second] using
    eastEntryAt_pairwiseFresh graph first second hij

end Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram
