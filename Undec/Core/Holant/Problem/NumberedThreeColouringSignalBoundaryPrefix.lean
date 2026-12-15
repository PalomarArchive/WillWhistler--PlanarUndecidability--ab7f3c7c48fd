module

public import Undec.Core.Holant.Problem.NumberedThreeColouringCombinedSignalBoundaryPacket

/-!
# Actual compact boundary semantics at every physical signal prefix

The complete source-paid south/east packet has fixed, fresh corner
labels. Every prefix therefore has a labeled boundary schedule and
an exact face-step semiconjugacy with the current physical map. The
four signal ports also have an exact marked first-return permutation
after every prefix.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram

set_option maxHeartbeats 2000000

open Undec.Core.Holant.Source
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringPhysicalDisjointTablesProgram
open NumberedThreeColouringPhysicalSignalJoinProgram

theorem graphSignalBoundaryPacket_prefix_sites
    (graph : NumberedThreeColouringGraph) (count : ℕ) :
    ((graphSignalBoundaryPacket graph).take count).map Prod.fst =
      (graphSignalTypedSites graph).take count := by
  have h := congrArg (List.take count)
    (graphSignalBoundaryPacket_sites graph)
  simpa only [List.map_take] using h

theorem graphSignalBoundaryPacket_prefix_labeled
    (graph : NumberedThreeColouringGraph) (count : ℕ) :
    let requests := graphHalfMatrixScheduleProgram.run graph
    FixedDartMap.LabeledBoundaryJoinSchedule
      (fun point : SouthBoundary graph =>
        crossingOuterDart requests point.1 point.2)
      (graphSignalInitialMap graph)
      ((graphSignalBoundaryPacket graph).take count) := by
  let requests := graphHalfMatrixScheduleProgram.run graph
  let embed : SouthBoundary graph → SouthDart graph :=
    fun point => crossingOuterDart requests point.1 point.2
  apply FixedDartMap.labeledBoundaryJoinSchedule_of_fresh
    (graphSignalInitialMap graph)
    (literalCellForestCode_wellFormed requests)
    embed ((graphSignalBoundaryPacket graph).take count)
  · intro entry hentry
    exact graphSignalBoundaryPacket_initialTargets graph entry
      (List.mem_of_mem_take hentry)
  · exact (graphSignalBoundaryPacket_fresh graph).take

theorem graphSignalBoundaryPacket_prefix_actualFaceStep
    (graph : NumberedThreeColouringGraph)
    (count : ℕ) (point : SouthBoundary graph) :
    let requests := graphHalfMatrixScheduleProgram.run graph
    let embed : SouthBoundary graph → SouthDart graph :=
      fun x => crossingOuterDart requests x.1 x.2
    ((graphSignalInitialMap graph).joinFold
      ((graphSignalTypedSites graph).take count)).faceStep
        (embed point) =
      embed (FixedDartMap.boundaryPermFold
        (boundaryShift requests.length)
        ((graphSignalBoundaryPacket graph).take count) point) := by
  let requests := graphHalfMatrixScheduleProgram.run graph
  let embed : SouthBoundary graph → SouthDart graph :=
    fun x => crossingOuterDart requests x.1 x.2
  have hstart : ∀ point,
      (graphSignalInitialMap graph).faceStep (embed point) =
        embed (boundaryShift requests.length point) := by
    intro point
    exact literalCellForestCode_boundaryShift requests point
  have hfold := FixedDartMap.joinFold_labeledBoundaryPermFaceStep
    (graphSignalInitialMap graph) embed
    (crossingOuterDart_injective requests)
    (boundaryShift requests.length) hstart
    ((graphSignalBoundaryPacket graph).take count)
    (graphSignalBoundaryPacket_prefix_labeled graph count) point
  rw [graphSignalBoundaryPacket_prefix_sites graph count] at hfold
  exact hfold

theorem graphSignalBoundaryPacket_marked
    (graph : NumberedThreeColouringGraph) :
    ∀ entry ∈ graphSignalBoundaryPacket graph,
      entry.2.1 ∈ signalMarked
        (graphHalfMatrixScheduleProgram.run graph).length ∧
      entry.2.2 ∈ signalMarked
        (graphHalfMatrixScheduleProgram.run graph).length := by
  intro entry hentry
  rcases List.mem_append.mp hentry with hsouth | heast
  · exact graphSouthBoundaryPacket_marked graph entry hsouth
  · obtain ⟨index, _, rfl⟩ := List.mem_ofFn.mp heast
    exact ⟨⟨2, rfl⟩, ⟨0, rfl⟩⟩

theorem graphSignalBoundaryPacket_prefix_signalFirstReturn
    (graph : NumberedThreeColouringGraph) (count : ℕ) :
    let requests := graphHalfMatrixScheduleProgram.run graph
    Undec.Core.Holant.Source.Permutation.FirstReturnOnMarked
      (FixedDartMap.boundaryPermFold
        (boundaryShift requests.length)
        ((graphSignalBoundaryPacket graph).take count))
      (signalMarked requests.length)
      (FixedDartMap.boundaryPermFold
        (boundarySignalReturn requests.length)
        ((graphSignalBoundaryPacket graph).take count)) := by
  let requests := graphHalfMatrixScheduleProgram.run graph
  exact FixedDartMap.boundaryPermFold_firstReturn
    (boundaryShift requests.length)
    (boundarySignalReturn requests.length)
    (signalMarked requests.length)
    ((graphSignalBoundaryPacket graph).take count)
    (by
      intro entry hentry
      exact graphSignalBoundaryPacket_marked graph entry
        (List.mem_of_mem_take hentry))
    (initialBoundary_signalFirstReturn requests.length)

end Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram
