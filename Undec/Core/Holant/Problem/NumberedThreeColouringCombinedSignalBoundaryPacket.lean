module

public import Undec.Core.Holant.Problem.NumberedThreeColouringEastLabeledPacket

/-!
# One labeled boundary packet for the complete physical signal fold

South predecessor corners have offsets 476/172, while east
predecessor corners have offsets 324/20. The two packets are
therefore fresh across the boundary between them. Their concatenation
is exactly the source-paid physical signal site list.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram

set_option maxHeartbeats 2000000

open Undec.Core.Holant.Source
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHalfMatrixGlueSchedule
open NumberedThreeColouringPhysicalDisjointTablesProgram
open NumberedThreeColouringPhysicalSignalJoinProgram

theorem southEastEntry_fresh
    (graph : NumberedThreeColouringGraph)
    (southIndex : Fin (southJoins graph.vertexCount).length)
    (eastIndex : Fin (eastJoins graph.vertexCount).length) :
    FixedDartMap.LabeledPacketFresh
      (southEntryAt graph southIndex)
      (eastEntryAt graph eastIndex) := by
  have hs := southEntryAt_numericCorners graph southIndex
  have he := eastEntryAt_numericCorners graph eastIndex
  change (southEntryAt graph southIndex).1.1.val =
      740 * (southEntryAt graph southIndex).2.1.1.val + 476 ∧
    (southEntryAt graph southIndex).1.2.val =
      740 * (southEntryAt graph southIndex).2.2.1.val + 172 at hs
  change (eastEntryAt graph eastIndex).1.1.val =
      740 * (eastEntryAt graph eastIndex).2.1.1.val + 324 ∧
    (eastEntryAt graph eastIndex).1.2.val =
      740 * (eastEntryAt graph eastIndex).2.2.1.val + 20 at he
  constructor
  · intro h
    have hval := congrArg Fin.val h
    omega
  constructor
  · intro h
    have hval := congrArg Fin.val h
    omega
  constructor
  · intro h
    have hval := congrArg Fin.val h
    omega
  · intro h
    have hval := congrArg Fin.val h
    omega

theorem graphSouthEastBoundaryPackets_crossFresh
    (graph : NumberedThreeColouringGraph) :
    ∀ south ∈ graphSouthBoundaryPacket graph,
      ∀ east ∈ graphEastBoundaryPacket graph,
        FixedDartMap.LabeledPacketFresh south east := by
  intro south hs east he
  obtain ⟨southIndex, _, rfl⟩ := List.mem_ofFn.mp hs
  obtain ⟨eastIndex, _, rfl⟩ := List.mem_ofFn.mp he
  exact southEastEntry_fresh graph southIndex eastIndex

noncomputable def graphSignalBoundaryPacket
    (graph : NumberedThreeColouringGraph) :
    List ((SouthDart graph × SouthDart graph) ×
      (SouthBoundary graph × SouthBoundary graph)) :=
  graphSouthBoundaryPacket graph ++ graphEastBoundaryPacket graph

theorem graphSignalBoundaryPacket_sites
    (graph : NumberedThreeColouringGraph) :
    (graphSignalBoundaryPacket graph).map Prod.fst =
      graphSignalTypedSites graph := by
  simp only [graphSignalBoundaryPacket, List.map_append,
    graphSouthBoundaryPacket_sites,
    graphEastBoundaryPacket_sites]
  exact List.take_append_drop _ _

theorem graphSignalBoundaryPacket_initialTargets
    (graph : NumberedThreeColouringGraph) :
    ∀ entry ∈ graphSignalBoundaryPacket graph,
      let requests := graphHalfMatrixScheduleProgram.run graph
      (literalCellForestCode requests).rotation entry.1.1 =
        crossingOuterDart requests entry.2.1.1 entry.2.1.2 ∧
      (literalCellForestCode requests).rotation entry.1.2 =
        crossingOuterDart requests entry.2.2.1 entry.2.2.2 := by
  intro entry hentry
  rcases List.mem_append.mp hentry with hsouth | heast
  · exact graphSouthBoundaryPacket_initialTargets graph entry hsouth
  · exact graphEastBoundaryPacket_initialTargets graph entry heast

theorem graphSignalBoundaryPacket_fresh
    (graph : NumberedThreeColouringGraph) :
    (graphSignalBoundaryPacket graph).Pairwise
      FixedDartMap.LabeledPacketFresh := by
  apply List.pairwise_append.mpr
  exact ⟨graphSouthBoundaryPacket_fresh graph,
    graphEastBoundaryPacket_fresh graph,
    graphSouthEastBoundaryPackets_crossFresh graph⟩

theorem graphSignalBoundaryPacket_labeled
    (graph : NumberedThreeColouringGraph) :
    let requests := graphHalfMatrixScheduleProgram.run graph
    FixedDartMap.LabeledBoundaryJoinSchedule
      (fun point : SouthBoundary graph =>
        crossingOuterDart requests point.1 point.2)
      (graphSignalInitialMap graph)
      (graphSignalBoundaryPacket graph) := by
  let requests := graphHalfMatrixScheduleProgram.run graph
  let embed : SouthBoundary graph → SouthDart graph :=
    fun point => crossingOuterDart requests point.1 point.2
  apply FixedDartMap.labeledBoundaryJoinSchedule_of_fresh
    (graphSignalInitialMap graph)
    (literalCellForestCode_wellFormed requests)
    embed (graphSignalBoundaryPacket graph)
  · intro entry hentry
    exact graphSignalBoundaryPacket_initialTargets graph entry hentry
  · exact graphSignalBoundaryPacket_fresh graph

end Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram
