module

public import Undec.Core.Holant.Problem.NumberedThreeColouringEastJoinPhysicalCut
public import Undec.Core.Holant.Problem.NumberedThreeColouringSouthTargetEmbedding

/-!
# Exact compact labels of checked physical east sites

Each source-paid east site joins the 324 predecessor corner of its
first guarded crossing to the 20 predecessor corner of its second.
Those literal darts are the E and W compact boundary targets.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinProgram

open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHalfMatrixGlueSchedule
open NumberedThreeColouringPhysicalDisjointTablesProgram
open NumberedThreeColouringPhysicalSignalJoinFoldProgram
open Undec.Core.Holant.Source

theorem eastRequest_site_boundaryLabels
    (graph : NumberedThreeColouringGraph)
    (first second : ℕ × ℕ)
    (hrequest : (first, second) ∈ eastJoins graph.vertexCount)
    (site : Fin (literalCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount ×
      Fin (literalCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount)
    (hsite : (site.1.val, site.2.val) =
      graphSignalRequestSite graph (false, (first, second))) :
    let requests := graphHalfMatrixScheduleProgram.run graph
    ∃ firstIndex secondIndex : Fin requests.length,
      requests[firstIndex.val].1 = first ∧
      requests[secondIndex.val].1 = second ∧
      site.1 = crossingSignalCorner requests firstIndex 2 ∧
      site.2 = crossingSignalCorner requests secondIndex 0 ∧
      (literalCellForestCode requests).rotation site.1 =
        crossingOuterDart requests firstIndex
          (crossingSignalPosition 2) ∧
      (literalCellForestCode requests).rotation site.2 =
        crossingOuterDart requests secondIndex
          (crossingSignalPosition 0) := by
  obtain ⟨i, j, hi, hj, hfirstCoord, hsecondCoord, hvalues⟩ :=
    eastRequest_site_intervals graph first second hrequest
  let requests := graphHalfMatrixScheduleProgram.run graph
  let firstIndex : Fin requests.length := ⟨i, hi⟩
  let secondIndex : Fin requests.length := ⟨j, hj⟩
  have hfirst : site.1 =
      crossingSignalCorner requests firstIndex 2 := by
    apply Fin.ext
    have h := congrArg Prod.fst (hsite.trans hvalues)
    simpa [crossingSignalCorner, guardedCrossing_signalPredecessor,
      firstIndex, requests] using h
  have hsecond : site.2 =
      crossingSignalCorner requests secondIndex 0 := by
    apply Fin.ext
    have h := congrArg Prod.snd (hsite.trans hvalues)
    simpa [crossingSignalCorner, guardedCrossing_signalPredecessor,
      secondIndex, requests] using h
  refine ⟨firstIndex, secondIndex, hfirstCoord,
    hsecondCoord, hfirst, hsecond, ?_, ?_⟩
  · rw [hfirst]
    exact literalCellForestCode_signalCornerRotation
      requests firstIndex 2
  · rw [hsecond]
    exact literalCellForestCode_signalCornerRotation
      requests secondIndex 0

end Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinProgram
