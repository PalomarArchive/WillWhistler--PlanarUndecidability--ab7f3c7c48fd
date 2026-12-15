module

public import Undec.Core.Holant.Problem.NumberedThreeColouringSouthJoinPhysicalCut
public import Undec.Core.Holant.Problem.NumberedThreeColouringCrossingBoundaryEmbedding
public import Undec.Core.Holant.Problem.NumberedThreeColouringSouthPacketComponent

/-!
# Exact compact labels of checked physical south sites

Each source-paid south site joins the 476 predecessor corner of its
first guarded crossing to the 172 predecessor corner of its second.
The labels below identify those literal darts with the S and N
positions of the compact 24-point boundary carrier and give their
initial rotation targets. This is the concrete endpoint needed to
apply the generic labeled boundary-fold theorems to the south packet.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinProgram

open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHalfMatrixGlueSchedule
open NumberedThreeColouringPhysicalDisjointTablesProgram
open NumberedThreeColouringPhysicalSignalJoinFoldProgram
open Undec.Core.Holant.Source

/-- Every checked south site has exact S/N labels on its two
guarded-crossing blocks, including the source cell coordinates. -/
theorem southRequest_site_boundaryLabels
    (graph : NumberedThreeColouringGraph)
    (first second : ℕ × ℕ)
    (hrequest : (first, second) ∈ southJoins graph.vertexCount)
    (site : Fin (literalCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount ×
      Fin (literalCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount)
    (hsite : (site.1.val, site.2.val) =
      graphSignalRequestSite graph (true, (first, second))) :
    let requests := graphHalfMatrixScheduleProgram.run graph
    ∃ firstIndex secondIndex : Fin requests.length,
      requests[firstIndex.val].1 = first ∧
      requests[secondIndex.val].1 = second ∧
      site.1 = crossingSignalCorner requests firstIndex 3 ∧
      site.2 = crossingSignalCorner requests secondIndex 1 ∧
      (literalCellForestCode requests).rotation site.1 =
        crossingOuterDart requests firstIndex
          (crossingSignalPosition 3) ∧
      (literalCellForestCode requests).rotation site.2 =
        crossingOuterDart requests secondIndex
          (crossingSignalPosition 1) := by
  obtain ⟨i, j, hi, hj, hfirstCoord, hsecondCoord, hvalues⟩ :=
    southRequest_site_intervals graph first second hrequest
  let requests := graphHalfMatrixScheduleProgram.run graph
  let firstIndex : Fin requests.length := ⟨i, hi⟩
  let secondIndex : Fin requests.length := ⟨j, hj⟩
  have hfirst : site.1 =
      crossingSignalCorner requests firstIndex 3 := by
    apply Fin.ext
    have h := congrArg Prod.fst (hsite.trans hvalues)
    simpa [crossingSignalCorner, guardedCrossing_signalPredecessor,
      firstIndex, requests] using h
  have hsecond : site.2 =
      crossingSignalCorner requests secondIndex 1 := by
    apply Fin.ext
    have h := congrArg Prod.snd (hsite.trans hvalues)
    simpa [crossingSignalCorner, guardedCrossing_signalPredecessor,
      secondIndex, requests] using h
  refine ⟨firstIndex, secondIndex, hfirstCoord,
    hsecondCoord, hfirst, hsecond, ?_, ?_⟩
  · rw [hfirst]
    exact literalCellForestCode_signalCornerRotation
      requests firstIndex 3
  · rw [hsecond]
    exact literalCellForestCode_signalCornerRotation
      requests secondIndex 1

end Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinProgram

namespace Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram

open Undec.Core.Holant.Source
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHalfMatrixGlueSchedule
open NumberedThreeColouringPhysicalDisjointTablesProgram
open NumberedThreeColouringPhysicalSignalJoinProgram

/-- Every site in the actual south prefix of the source-paid fold
has S/N compact labels and exact initial boundary targets. -/
theorem graphSouthSite_boundaryLabels
    (graph : NumberedThreeColouringGraph)
    (site : Fin (literalCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount ×
      Fin (literalCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount)
    (hsite : site ∈ (graphSignalTypedSites graph).take
      (southJoins graph.vertexCount).length) :
    let requests := graphHalfMatrixScheduleProgram.run graph
    ∃ firstIndex secondIndex : Fin requests.length,
      site.1 = crossingSignalCorner requests firstIndex 3 ∧
      site.2 = crossingSignalCorner requests secondIndex 1 ∧
      (literalCellForestCode requests).rotation site.1 =
        crossingOuterDart requests firstIndex
          (crossingSignalPosition 3) ∧
      (literalCellForestCode requests).rotation site.2 =
        crossingOuterDart requests secondIndex
          (crossingSignalPosition 1) := by
  obtain ⟨index, hindex, hsiteEq⟩ :=
    List.mem_iff_getElem.mp hsite
  have hindexSouth : index <
      (southJoins graph.vertexCount).length := by
    have hlength := hindex
    simp only [List.length_take] at hlength
    omega
  have hindexTyped : index < (graphSignalTypedSites graph).length := by
    have hlength := hindex
    simp only [List.length_take] at hlength
    omega
  let indexFin : Fin (southJoins graph.vertexCount).length :=
    ⟨index, hindexSouth⟩
  let pair := (southJoins graph.vertexCount)[index]
  have hpair : pair ∈ southJoins graph.vertexCount :=
    List.getElem_mem _
  have hvalues := typed_south_site_values graph indexFin
  have hsiteSource : (site.1.val, site.2.val) =
      graphSignalRequestSite graph (true, pair) := by
    have hsiteTyped :
        (graphSignalTypedSites graph)[index]'hindexTyped = site := by
      simpa only [List.getElem_take] using hsiteEq
    rw [← hsiteTyped]
    exact Prod.ext hvalues.1 hvalues.2
  obtain ⟨firstIndex, secondIndex, _, _, hfirst, hsecond,
      hfirstRotation, hsecondRotation⟩ :=
    southRequest_site_boundaryLabels graph pair.1 pair.2
      hpair site hsiteSource
  exact ⟨firstIndex, secondIndex, hfirst, hsecond,
    hfirstRotation, hsecondRotation⟩

end Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram
