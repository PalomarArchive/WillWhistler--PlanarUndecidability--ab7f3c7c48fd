module

public import Undec.Core.Holant.Problem.NumberedThreeColouringEastPacketOrder
public import Undec.Core.Holant.Problem.NumberedThreeColouringEastJoinPhysicalCut
public import Undec.Core.Holant.Problem.NumberedThreeColouringSouthJoinPhysicalCut

/-!
# Physical column-gap cuts in the guarded crossing forest

A predicate on the fixed numbered dart carrier reads the crossing
block's source column. It is invariant under the initial rotation and
pairing; its values at checked south/east physical sites are exactly
the values at their requested cells.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinProgram

open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHalfMatrixGlueSchedule
open NumberedThreeColouringPhysicalDisjointTablesProgram
open NumberedThreeColouringPhysicalSignalJoinFoldProgram

def crossingEastColumnGapCut
    (requests : List ((ℕ × ℕ) × Bool)) (gap : ℕ)
    (dart : Fin (literalCellForestCode requests).dartCount) : Prop :=
  let block := crossingBlockLabel requests dart
  if hblock : block < requests.length then
    eastColumnGapCut gap requests[block].1
  else False

theorem crossingEastColumnGapCut_congr_label
    (requests : List ((ℕ × ℕ) × Bool)) (gap : ℕ)
    (first second : Fin (literalCellForestCode requests).dartCount)
    (hlabel : crossingBlockLabel requests first =
      crossingBlockLabel requests second) :
    crossingEastColumnGapCut requests gap first ↔
      crossingEastColumnGapCut requests gap second := by
  simp only [crossingEastColumnGapCut, hlabel]

theorem crossingEastColumnGapCut_rotation
    (requests : List ((ℕ × ℕ) × Bool)) (gap : ℕ)
    (dart : Fin (literalCellForestCode requests).dartCount) :
    crossingEastColumnGapCut requests gap
        ((literalCellForestCode requests).rotation dart) ↔
      crossingEastColumnGapCut requests gap dart :=
  crossingEastColumnGapCut_congr_label requests gap _ _
    (crossingBlockLabel_rotation requests dart)

theorem crossingEastColumnGapCut_pairing
    (requests : List ((ℕ × ℕ) × Bool)) (gap : ℕ)
    (dart : Fin (literalCellForestCode requests).dartCount) :
    crossingEastColumnGapCut requests gap
        ((literalCellForestCode requests).pairing dart) ↔
      crossingEastColumnGapCut requests gap dart :=
  crossingEastColumnGapCut_congr_label requests gap _ _
    (crossingBlockLabel_pairing requests dart)

theorem crossingEastColumnGapCut_of_interval
    (requests : List ((ℕ × ℕ) × Bool))
    (gap index : ℕ) (hindex : index < requests.length)
    (offset : ℕ) (hoffset : offset < 740)
    (dart : Fin (literalCellForestCode requests).dartCount)
    (hdart : dart.val = 740 * index + offset) :
    crossingEastColumnGapCut requests gap dart ↔
      eastColumnGapCut gap requests[index].1 := by
  have hlabel := crossingBlockLabel_of_interval
    requests index hindex offset hoffset dart hdart
  simp [crossingEastColumnGapCut, hlabel, hindex]

/-- Physical column-gap readout for either direction of a checked
south request. -/
theorem southRequest_site_eastColumnGapCut
    (graph : NumberedThreeColouringGraph)
    (first second : ℕ × ℕ)
    (hrequest : (first, second) ∈ southJoins graph.vertexCount)
    (site :
      Fin (literalCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount ×
      Fin (literalCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount)
    (hsite : (site.1.val, site.2.val) =
      graphSignalRequestSite graph (true, (first, second)))
    (gap : ℕ) :
    (crossingEastColumnGapCut
        (graphHalfMatrixScheduleProgram.run graph) gap site.1 ↔
      eastColumnGapCut gap first) ∧
    (crossingEastColumnGapCut
        (graphHalfMatrixScheduleProgram.run graph) gap site.2 ↔
      eastColumnGapCut gap second) := by
  obtain ⟨i, j, hi, hj, hfirst, hsecond, hvalues⟩ :=
    southRequest_site_intervals graph first second hrequest
  have hfirstValue : site.1.val = 740 * i + 476 :=
    (congrArg Prod.fst hsite).trans (congrArg Prod.fst hvalues)
  have hsecondValue : site.2.val = 740 * j + 172 :=
    (congrArg Prod.snd hsite).trans (congrArg Prod.snd hvalues)
  exact ⟨
    (crossingEastColumnGapCut_of_interval
      (graphHalfMatrixScheduleProgram.run graph)
      gap i hi 476 (by omega) site.1 hfirstValue).trans (by rw [hfirst]),
    (crossingEastColumnGapCut_of_interval
      (graphHalfMatrixScheduleProgram.run graph)
      gap j hj 172 (by omega) site.2 hsecondValue).trans (by rw [hsecond])⟩

/-- Physical column-gap readout for either direction of a checked
east request. -/
theorem eastRequest_site_eastColumnGapCut
    (graph : NumberedThreeColouringGraph)
    (first second : ℕ × ℕ)
    (hrequest : (first, second) ∈ eastJoins graph.vertexCount)
    (site :
      Fin (literalCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount ×
      Fin (literalCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount)
    (hsite : (site.1.val, site.2.val) =
      graphSignalRequestSite graph (false, (first, second)))
    (gap : ℕ) :
    (crossingEastColumnGapCut
        (graphHalfMatrixScheduleProgram.run graph) gap site.1 ↔
      eastColumnGapCut gap first) ∧
    (crossingEastColumnGapCut
        (graphHalfMatrixScheduleProgram.run graph) gap site.2 ↔
      eastColumnGapCut gap second) := by
  obtain ⟨i, j, hi, hj, hfirst, hsecond, hvalues⟩ :=
    eastRequest_site_intervals graph first second hrequest
  have hfirstValue : site.1.val = 740 * i + 324 :=
    (congrArg Prod.fst hsite).trans (congrArg Prod.fst hvalues)
  have hsecondValue : site.2.val = 740 * j + 20 :=
    (congrArg Prod.snd hsite).trans (congrArg Prod.snd hvalues)
  exact ⟨
    (crossingEastColumnGapCut_of_interval
      (graphHalfMatrixScheduleProgram.run graph)
      gap i hi 324 (by omega) site.1 hfirstValue).trans (by rw [hfirst]),
    (crossingEastColumnGapCut_of_interval
      (graphHalfMatrixScheduleProgram.run graph)
      gap j hj 20 (by omega) site.2 hsecondValue).trans (by rw [hsecond])⟩

end Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinProgram
