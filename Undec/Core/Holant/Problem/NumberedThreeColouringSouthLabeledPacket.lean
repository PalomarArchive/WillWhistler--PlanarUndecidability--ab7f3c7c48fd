module

public import Undec.Core.Holant.Problem.NumberedThreeColouringSouthBoundaryLabels
public import Undec.Core.Holant.Problem.NumberedThreeColouringInitialSignalFirstReturn
public import Undec.Core.Holant.Source.MapFiniteCornerJoinFreshTarget
public import Undec.Core.Holant.Source.MapFiniteCornerJoinBoundaryPermFold

/-!
# Actual graph-indexed labeled south packet

Every source-paid south site carries a chosen but exact pair of
crossing-block indices. The labels point to its literal south and
north exterior targets on the compact 24-position boundary. The
packet keeps the source order and the actual typed physical sites.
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

abbrev SouthBoundary (graph : NumberedThreeColouringGraph) :=
  Fin (graphHalfMatrixScheduleProgram.run graph).length × Fin 24

abbrev SouthDart (graph : NumberedThreeColouringGraph) :=
  Fin (literalCellForestCode
    (graphHalfMatrixScheduleProgram.run graph)).dartCount

private theorem southLength_le_typed
    (graph : NumberedThreeColouringGraph) :
    (southJoins graph.vertexCount).length ≤
      (graphSignalTypedSites graph).length := by
  have h := congrArg List.length (graphSignalTypedSites_values graph)
  simp only [graphSignalSites, graphSignalRequests,
    List.length_map, List.length_append] at h
  omega

noncomputable def southSiteAt
    (graph : NumberedThreeColouringGraph)
    (index : Fin (southJoins graph.vertexCount).length) :
    SouthDart graph × SouthDart graph :=
  (graphSignalTypedSites graph)[index.val]'(by
    have h := southLength_le_typed graph
    omega)

def southPairAt
    (graph : NumberedThreeColouringGraph)
    (index : Fin (southJoins graph.vertexCount).length) :
    (ℕ × ℕ) × (ℕ × ℕ) :=
  (southJoins graph.vertexCount)[index.val]

theorem southSiteAt_values
    (graph : NumberedThreeColouringGraph)
    (index : Fin (southJoins graph.vertexCount).length) :
    ((southSiteAt graph index).1.val,
      (southSiteAt graph index).2.val) =
        graphSignalRequestSite graph
          (true, southPairAt graph index) := by
  have h := typed_south_site_values graph index
  exact Prod.ext h.1 h.2

/-- Certified cell indices at the ends of a south join. -/
@[no_expose]
noncomputable def southIndexWitness
    (graph : NumberedThreeColouringGraph)
    (index : Fin (southJoins graph.vertexCount).length) :
    { indices : Fin (graphHalfMatrixScheduleProgram.run graph).length ×
        Fin (graphHalfMatrixScheduleProgram.run graph).length //
      let requests := graphHalfMatrixScheduleProgram.run graph
      let pair := southPairAt graph index
      let site := southSiteAt graph index
      requests[indices.1.val].1 = pair.1 ∧
      requests[indices.2.val].1 = pair.2 ∧
      site.1 = crossingSignalCorner requests indices.1 3 ∧
      site.2 = crossingSignalCorner requests indices.2 1 ∧
      (literalCellForestCode requests).rotation site.1 =
        crossingOuterDart requests indices.1
          (crossingSignalPosition 3) ∧
      (literalCellForestCode requests).rotation site.2 =
        crossingOuterDart requests indices.2
          (crossingSignalPosition 1) } := by
  classical
  let pair := southPairAt graph index
  let site := southSiteAt graph index
  have hpair : pair ∈ southJoins graph.vertexCount :=
    List.getElem_mem _
  let h := southRequest_site_boundaryLabels graph pair.1 pair.2
    hpair site (southSiteAt_values graph index)
  let firstIndex := Classical.choose h
  let secondIndex := Classical.choose (Classical.choose_spec h)
  have hspec := Classical.choose_spec
    (Classical.choose_spec h)
  exact ⟨(firstIndex, secondIndex), hspec⟩

noncomputable def southLabelAt
    (graph : NumberedThreeColouringGraph)
    (index : Fin (southJoins graph.vertexCount).length) :
    SouthBoundary graph × SouthBoundary graph :=
  (((southIndexWitness graph index).val.1,
      crossingSignalPosition 3),
    ((southIndexWitness graph index).val.2,
      crossingSignalPosition 1))

noncomputable def southEntryAt
    (graph : NumberedThreeColouringGraph)
    (index : Fin (southJoins graph.vertexCount).length) :
    ((SouthDart graph × SouthDart graph) ×
      (SouthBoundary graph × SouthBoundary graph)) :=
  (southSiteAt graph index, southLabelAt graph index)

noncomputable def graphSouthBoundaryPacket
    (graph : NumberedThreeColouringGraph) :
    List ((SouthDart graph × SouthDart graph) ×
      (SouthBoundary graph × SouthBoundary graph)) :=
  List.ofFn (southEntryAt graph)

theorem graphSouthBoundaryPacket_length
    (graph : NumberedThreeColouringGraph) :
    (graphSouthBoundaryPacket graph).length =
      (southJoins graph.vertexCount).length := by
  simp [graphSouthBoundaryPacket]

theorem graphSouthBoundaryPacket_getElem
    (graph : NumberedThreeColouringGraph)
    (index : Fin (southJoins graph.vertexCount).length) :
    (graphSouthBoundaryPacket graph)[index.val]'(by
      rw [graphSouthBoundaryPacket_length]
      exact index.isLt) = southEntryAt graph index := by
  simp [graphSouthBoundaryPacket]

/-- The labeled packet retains the exact ordered physical south
prefix from the source-paid graph compiler. -/
theorem graphSouthBoundaryPacket_sites
    (graph : NumberedThreeColouringGraph) :
    (graphSouthBoundaryPacket graph).map Prod.fst =
      (graphSignalTypedSites graph).take
        (southJoins graph.vertexCount).length := by
  apply List.ext_getElem
  · simp [graphSouthBoundaryPacket,
      List.length_take, southLength_le_typed graph]
  · intro index hleft hright
    have hindex : index < (southJoins graph.vertexCount).length := by
      simpa only [graphSouthBoundaryPacket_length,
        List.length_map] using hleft
    let i : Fin (southJoins graph.vertexCount).length :=
      ⟨index, hindex⟩
    rw [List.getElem_map, graphSouthBoundaryPacket_getElem
      graph i]
    simp [i, southEntryAt, southSiteAt]

theorem southEntryAt_initialTargets
    (graph : NumberedThreeColouringGraph)
    (index : Fin (southJoins graph.vertexCount).length) :
    let requests := graphHalfMatrixScheduleProgram.run graph
    let entry := southEntryAt graph index
    (literalCellForestCode requests).rotation entry.1.1 =
      crossingOuterDart requests entry.2.1.1 entry.2.1.2 ∧
    (literalCellForestCode requests).rotation entry.1.2 =
      crossingOuterDart requests entry.2.2.1 entry.2.2.2 := by
  exact ⟨(southIndexWitness graph index).property.2.2.2.2.1,
    (southIndexWitness graph index).property.2.2.2.2.2⟩

theorem graphSouthBoundaryPacket_initialTargets
    (graph : NumberedThreeColouringGraph) :
    ∀ entry ∈ graphSouthBoundaryPacket graph,
      let requests := graphHalfMatrixScheduleProgram.run graph
      (literalCellForestCode requests).rotation entry.1.1 =
        crossingOuterDart requests entry.2.1.1 entry.2.1.2 ∧
      (literalCellForestCode requests).rotation entry.1.2 =
        crossingOuterDart requests entry.2.2.1 entry.2.2.2 := by
  intro entry hentry
  obtain ⟨index, _, rfl⟩ := List.mem_ofFn.mp hentry
  exact southEntryAt_initialTargets graph index

theorem graphSouthBoundaryPacket_marked
    (graph : NumberedThreeColouringGraph) :
    ∀ entry ∈ graphSouthBoundaryPacket graph,
      entry.2.1 ∈ signalMarked
        (graphHalfMatrixScheduleProgram.run graph).length ∧
      entry.2.2 ∈ signalMarked
        (graphHalfMatrixScheduleProgram.run graph).length := by
  intro entry hentry
  obtain ⟨index, _, rfl⟩ := List.mem_ofFn.mp hentry
  constructor
  · exact ⟨3, rfl⟩
  · exact ⟨1, rfl⟩

theorem southEntryAt_cells
    (graph : NumberedThreeColouringGraph)
    (index : Fin (southJoins graph.vertexCount).length) :
    let requests := graphHalfMatrixScheduleProgram.run graph
    let entry := southEntryAt graph index
    requests[entry.2.1.1.val].1 = (southPairAt graph index).1 ∧
      requests[entry.2.2.1.val].1 = (southPairAt graph index).2 := by
  exact ⟨(southIndexWitness graph index).property.1,
    (southIndexWitness graph index).property.2.1⟩

theorem southEntryAt_numericCorners
    (graph : NumberedThreeColouringGraph)
    (index : Fin (southJoins graph.vertexCount).length) :
    let entry := southEntryAt graph index
    entry.1.1.val = 740 * entry.2.1.1.val + 476 ∧
      entry.1.2.val = 740 * entry.2.2.1.val + 172 := by
  have hfirst := congrArg Fin.val
    (southIndexWitness graph index).property.2.2.1
  have hsecond := congrArg Fin.val
    (southIndexWitness graph index).property.2.2.2.1
  constructor
  · simpa [southEntryAt, southLabelAt, crossingSignalCorner,
      guardedCrossing_signalPredecessor] using hfirst
  · simpa [southEntryAt, southLabelAt, crossingSignalCorner,
      guardedCrossing_signalPredecessor] using hsecond

theorem southEntryAt_pairwiseFresh
    (graph : NumberedThreeColouringGraph)
    (earlier later : Fin (southJoins graph.vertexCount).length)
    (hbefore : earlier < later) :
    FixedDartMap.LabeledPacketFresh
      (southEntryAt graph earlier) (southEntryAt graph later) := by
  let first := southEntryAt graph earlier
  let second := southEntryAt graph later
  have hfirstNum := southEntryAt_numericCorners graph earlier
  have hsecondNum := southEntryAt_numericCorners graph later
  have hfirstCells := southEntryAt_cells graph earlier
  have hsecondCells := southEntryAt_cells graph later
  have horder := southJoins_earlier_rowMajorBefore
    graph.vertexCount earlier later hbefore
  change first.1.1.val = 740 * first.2.1.1.val + 476 ∧
    first.1.2.val = 740 * first.2.2.1.val + 172 at hfirstNum
  change second.1.1.val = 740 * second.2.1.1.val + 476 ∧
    second.1.2.val = 740 * second.2.2.1.val + 172 at hsecondNum
  change rowMajorBefore (southPairAt graph earlier).1
    (southPairAt graph later).1 at horder
  have hsourceNe :
      (southPairAt graph earlier).1 ≠
        (southPairAt graph later).1 := by
    intro heq
    rcases horder with hrow | ⟨hrow, hcol⟩
    · have hrowEq := congrArg Prod.fst heq
      omega
    · have hcolEq := congrArg Prod.snd heq
      omega
  have htargetNe :
      (southPairAt graph earlier).2 ≠
        (southPairAt graph later).2 := by
    intro heq
    have hfirstSouth := southJoins_second_eq_south
      graph.vertexCount (southPairAt graph earlier)
      (by simp [southPairAt])
    have hsecondSouth := southJoins_second_eq_south
      graph.vertexCount (southPairAt graph later)
      (by simp [southPairAt])
    have hsourceEq : (southPairAt graph earlier).1 =
        (southPairAt graph later).1 := by
      rw [hfirstSouth, hsecondSouth] at heq
      simp only [south, Prod.mk.injEq] at heq
      apply Prod.ext
      · omega
      · exact heq.2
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

theorem graphSouthBoundaryPacket_fresh
    (graph : NumberedThreeColouringGraph) :
    (graphSouthBoundaryPacket graph).Pairwise
      FixedDartMap.LabeledPacketFresh := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  let first : Fin (southJoins graph.vertexCount).length :=
    ⟨i, by simpa only [graphSouthBoundaryPacket_length] using hi⟩
  let second : Fin (southJoins graph.vertexCount).length :=
    ⟨j, by simpa only [graphSouthBoundaryPacket_length] using hj⟩
  simpa [graphSouthBoundaryPacket, first, second] using
    southEntryAt_pairwiseFresh graph first second hij

/-- The chosen compact labels are valid at every evolving physical
south join because all 476/172 predecessor corners are pairwise
fresh. -/
theorem graphSouthBoundaryPacket_labeled
    (graph : NumberedThreeColouringGraph) :
    let requests := graphHalfMatrixScheduleProgram.run graph
    FixedDartMap.LabeledBoundaryJoinSchedule
      (fun point : SouthBoundary graph =>
        crossingOuterDart requests point.1 point.2)
      (graphSignalInitialMap graph)
      (graphSouthBoundaryPacket graph) := by
  let requests := graphHalfMatrixScheduleProgram.run graph
  let embed : SouthBoundary graph → SouthDart graph :=
    fun point => crossingOuterDart requests point.1 point.2
  apply FixedDartMap.labeledBoundaryJoinSchedule_of_fresh
    (graphSignalInitialMap graph)
    (literalCellForestCode_wellFormed requests)
    embed (graphSouthBoundaryPacket graph)
  · intro entry hentry
    exact graphSouthBoundaryPacket_initialTargets graph
      entry hentry
  · exact graphSouthBoundaryPacket_fresh graph

/-- The actual map after all source-paid south sites has its face
successor represented by the compact south boundary permutation. -/
theorem graphSouthBoundaryPacket_actualFaceStep
    (graph : NumberedThreeColouringGraph)
    (point : SouthBoundary graph) :
    let requests := graphHalfMatrixScheduleProgram.run graph
    let initial := graphSignalInitialMap graph
    let embed : SouthBoundary graph → SouthDart graph :=
      fun x => crossingOuterDart requests x.1 x.2
    (initial.joinFold ((graphSignalTypedSites graph).take
      (southJoins graph.vertexCount).length)).faceStep
        (embed point) =
      embed (FixedDartMap.boundaryPermFold
        (boundaryShift requests.length)
        (graphSouthBoundaryPacket graph) point) := by
  let requests := graphHalfMatrixScheduleProgram.run graph
  let embed : SouthBoundary graph → SouthDart graph :=
    fun point => crossingOuterDart requests point.1 point.2
  have hstep : ∀ point,
      (graphSignalInitialMap graph).faceStep (embed point) =
        embed (boundaryShift requests.length point) := by
    intro point
    exact literalCellForestCode_boundaryShift requests point
  have hfold := FixedDartMap.joinFold_labeledBoundaryPermFaceStep
    (graphSignalInitialMap graph) embed
    (crossingOuterDart_injective requests)
    (boundaryShift requests.length) hstep
    (graphSouthBoundaryPacket graph)
    (graphSouthBoundaryPacket_labeled graph) point
  rw [graphSouthBoundaryPacket_sites graph] at hfold
  exact hfold

/-- The complete physical south packet has an exact compact
first-return presentation on all four signal targets of every
guarded crossing. The resulting return permutation is the literal
fold of S/N output swaps on the initial four-cycle permutation. -/
theorem graphSouthBoundaryPacket_signalFirstReturn
    (graph : NumberedThreeColouringGraph) :
    let requests := graphHalfMatrixScheduleProgram.run graph
    Undec.Core.Holant.Source.Permutation.FirstReturnOnMarked
      (FixedDartMap.boundaryPermFold
        (boundaryShift requests.length)
        (graphSouthBoundaryPacket graph))
      (signalMarked requests.length)
      (FixedDartMap.boundaryPermFold
        (boundarySignalReturn requests.length)
        (graphSouthBoundaryPacket graph)) := by
  let requests := graphHalfMatrixScheduleProgram.run graph
  exact FixedDartMap.boundaryPermFold_firstReturn
    (boundaryShift requests.length)
    (boundarySignalReturn requests.length)
    (signalMarked requests.length)
    (graphSouthBoundaryPacket graph)
    (graphSouthBoundaryPacket_marked graph)
    (initialBoundary_signalFirstReturn requests.length)

theorem graphSouthBoundaryPacket_signalClosed
    (graph : NumberedThreeColouringGraph) :
    let requests := graphHalfMatrixScheduleProgram.run graph
    ∀ point ∈ signalMarked requests.length,
      FixedDartMap.boundaryPermFold
        (boundarySignalReturn requests.length)
        (graphSouthBoundaryPacket graph) point ∈
          signalMarked requests.length := by
  let requests := graphHalfMatrixScheduleProgram.run graph
  exact FixedDartMap.boundaryPermFold_markedClosed
    (boundarySignalReturn requests.length)
    (signalMarked requests.length)
    (graphSouthBoundaryPacket graph)
    (graphSouthBoundaryPacket_marked graph)
    (initialBoundary_signalClosed requests.length)

/-- The compact target labels themselves are pairwise fresh, not
just their physical predecessor corners. -/
theorem graphSouthBoundaryPacket_labelFresh
    (graph : NumberedThreeColouringGraph) :
    ((graphSouthBoundaryPacket graph).map Prod.snd).Pairwise
      Undec.Core.Holant.Source.Permutation.FreshPair := by
  let requests := graphHalfMatrixScheduleProgram.run graph
  let embed : SouthBoundary graph → SouthDart graph :=
    fun point => crossingOuterDart requests point.1 point.2
  exact FixedDartMap.labelPairwise_of_siteFresh
    (graphSignalInitialMap graph)
    (literalCellForestCode_wellFormed requests)
    embed (graphSouthBoundaryPacket graph)
    (graphSouthBoundaryPacket_initialTargets graph)
    (graphSouthBoundaryPacket_fresh graph)

/-- A signal target untouched by all south joins retains its initial
four-cycle successor in the exact south return permutation. -/
theorem graphSouthBoundaryPacket_return_of_avoids
    (graph : NumberedThreeColouringGraph)
    (point value : SouthBoundary graph)
    (hstart : boundarySignalReturn
      (graphHalfMatrixScheduleProgram.run graph).length point = value)
    (havoid : ∀ entry ∈ graphSouthBoundaryPacket graph,
      value ≠ entry.2.1 ∧ value ≠ entry.2.2) :
    FixedDartMap.boundaryPermFold
        (boundarySignalReturn
          (graphHalfMatrixScheduleProgram.run graph).length)
        (graphSouthBoundaryPacket graph) point = value := by
  rw [FixedDartMap.boundaryPermFold_eq_swapFoldFrom]
  apply Undec.Core.Holant.Source.Permutation.swapFoldFrom_apply_of_avoids
    _ _ _ _ hstart
  intro labels hlabels
  obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp hlabels
  exact havoid entry hentry

/-- If an initial successor is selected by one south join, its
successor after the entire packet is that join's opposite S/N label. -/
theorem graphSouthBoundaryPacket_return_of_selected
    (graph : NumberedThreeColouringGraph)
    (entry : (SouthDart graph × SouthDart graph) ×
      (SouthBoundary graph × SouthBoundary graph))
    (hentry : entry ∈ graphSouthBoundaryPacket graph)
    (point : SouthBoundary graph)
    (hstart : boundarySignalReturn
      (graphHalfMatrixScheduleProgram.run graph).length point =
        entry.2.1) :
    FixedDartMap.boundaryPermFold
        (boundarySignalReturn
          (graphHalfMatrixScheduleProgram.run graph).length)
        (graphSouthBoundaryPacket graph) point = entry.2.2 := by
  rw [FixedDartMap.boundaryPermFold_eq_swapFoldFrom]
  apply Undec.Core.Holant.Source.Permutation.swapFoldFrom_apply_of_selected
    _ _ (graphSouthBoundaryPacket_labelFresh graph)
    entry.2 (by exact List.mem_map.mpr ⟨entry, hentry, rfl⟩)
    point hstart

theorem graphSouthBoundaryPacket_return_of_selected_second
    (graph : NumberedThreeColouringGraph)
    (entry : (SouthDart graph × SouthDart graph) ×
      (SouthBoundary graph × SouthBoundary graph))
    (hentry : entry ∈ graphSouthBoundaryPacket graph)
    (point : SouthBoundary graph)
    (hstart : boundarySignalReturn
      (graphHalfMatrixScheduleProgram.run graph).length point =
        entry.2.2) :
    FixedDartMap.boundaryPermFold
        (boundarySignalReturn
          (graphHalfMatrixScheduleProgram.run graph).length)
        (graphSouthBoundaryPacket graph) point = entry.2.1 := by
  rw [FixedDartMap.boundaryPermFold_eq_swapFoldFrom]
  apply Undec.Core.Holant.Source.Permutation.swapFoldFrom_apply_of_selected_second
    _ _ (graphSouthBoundaryPacket_labelFresh graph)
    entry.2 (by exact List.mem_map.mpr ⟨entry, hentry, rfl⟩)
    point hstart

end Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram
