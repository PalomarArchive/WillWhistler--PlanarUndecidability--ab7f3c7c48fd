module

public import Undec.Core.Holant.Problem.PlanarPottsRadialE5SelectedPath
public import Undec.Core.Holant.Problem.PlanarPottsFlowDegreeOne
public import Mathlib.Tactic

/-!
# A selected public dart of degree one cancels its flow term

A sorted public edge subset is lifted to both darts of each selected
paired edge. If exactly one selected dart lies at a rotation orbit,
then its edge is a nonloop occurrence uniquely incident to that
vertex. The existing sorted-occurrence flow cancellation applies.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

private theorem sortedRepresentative_lt_pairing
    (input : PlanarPottsInput)
    (edge : Fin (planarPottsSortedEdgeRepresentatives input.val).length) :
    (planarPottsSortedEdgeRepresentatives input.val)[edge] <
      input.val.pairing
        ((planarPottsSortedEdgeRepresentatives input.val)[edge]) := by
  have hmem :
      (planarPottsSortedEdgeRepresentatives input.val)[edge] ∈
        planarPottsEdgeRepresentatives input.val :=
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem edge.isLt)
  exact (Finset.mem_filter.mp hmem).2

/-- Exactly one selected dart at a public rotation vertex gives a
degree-one selected occurrence in the sorted edge graph. -/
theorem sorted_degreeOne_of_selectedDart_degreeOne
    (input : PlanarPottsInput)
    (selected : Finset
      (Fin (planarPottsSortedEdgeRepresentatives input.val).length))
    (vertexDart : Fin input.val.dartCount)
    (hdegree : HasSelectedDartDegreeOneAt input
      (pairedDartSelection input
        (planarPottsSortedSelectedDarts input selected))
      vertexDart) :
    ∃ edge ∈ selected,
      let vertex := canonicalOrbitIndex
        (input.val.rotationPermutation input.property.1) vertexDart
      (((planarPottsSortedOccurrenceGraph input).source edge = vertex ∧
        (planarPottsSortedOccurrenceGraph input).target edge ≠ vertex) ∨
       ((planarPottsSortedOccurrenceGraph input).target edge = vertex ∧
        (planarPottsSortedOccurrenceGraph input).source edge ≠ vertex)) ∧
      ∀ other ∈ selected,
        (planarPottsSortedOccurrenceGraph input).source other = vertex ∨
          (planarPottsSortedOccurrenceGraph input).target other = vertex →
            other = edge := by
  let selectedDarts := pairedDartSelection input
    (planarPottsSortedSelectedDarts input selected)
  let rotation := input.val.rotationPermutation input.property.1
  let vertex := canonicalOrbitIndex rotation vertexDart
  let rep (edge : Fin
      (planarPottsSortedEdgeRepresentatives input.val).length) :=
    (planarPottsSortedEdgeRepresentatives input.val)[edge]
  obtain ⟨chosen, hchosen, hvertex, hunique⟩ := hdegree
  have hchosenRep : min chosen (input.val.pairing chosen) ∈
      planarPottsSortedSelectedDarts input selected := by
    simpa [selectedDarts, pairedDartSelection] using hchosen
  obtain ⟨edge, hedge, hrep⟩ :=
    Finset.mem_image.mp hchosenRep
  have hrep' : rep edge = min chosen (input.val.pairing chosen) := hrep
  have hpairSelected : input.val.pairing chosen ∈ selectedDarts :=
    (pairedDartSelection_pairing_iff input
      (planarPottsSortedSelectedDarts input selected) chosen).mpr hchosen
  have hpairNotVertex :
      canonicalOrbitIndex rotation (input.val.pairing chosen) ≠ vertex := by
    intro hpairVertex
    have heq := hunique (input.val.pairing chosen)
      hpairSelected hpairVertex
    exact (input.property.1.2.2 chosen) heq
  have hchosenCases : chosen = rep edge ∨
      input.val.pairing chosen = rep edge := by
    have hminCases : chosen = min chosen (input.val.pairing chosen) ∨
        input.val.pairing chosen =
          min chosen (input.val.pairing chosen) := by
      rcases le_total chosen (input.val.pairing chosen) with h | h
      · exact Or.inl (min_eq_left h).symm
      · exact Or.inr (min_eq_right h).symm
    simpa only [← hrep'] using hminCases
  refine ⟨edge, hedge, ?_, ?_⟩
  · change ((canonicalOrbitIndex rotation (rep edge) = vertex ∧
        canonicalOrbitIndex rotation (input.val.pairing (rep edge)) ≠
          vertex) ∨
       (canonicalOrbitIndex rotation (input.val.pairing (rep edge)) =
          vertex ∧
        canonicalOrbitIndex rotation (rep edge) ≠ vertex))
    rcases hchosenCases with hfirst | hsecond
    · left
      subst chosen
      exact ⟨hvertex, hpairNotVertex⟩
    · right
      have hmate : chosen = input.val.pairing (rep edge) := by
        have h := congrArg input.val.pairing hsecond
        rw [input.property.1.2.1] at h
        exact h
      have hrepNotVertex :
          canonicalOrbitIndex rotation (rep edge) ≠ vertex := by
        rw [← hsecond]
        exact hpairNotVertex
      rw [← hmate]
      exact ⟨hvertex, hrepNotVertex⟩
  · intro other hother hincident
    let otherRep := rep other
    have hotherLt : otherRep < input.val.pairing otherRep :=
      sortedRepresentative_lt_pairing input other
    have hotherRepSelected : otherRep ∈
        planarPottsSortedSelectedDarts input selected := by
      exact Finset.mem_image.mpr ⟨other, hother, rfl⟩
    have hotherSelected : otherRep ∈ selectedDarts := by
      simpa [selectedDarts, pairedDartSelection,
        min_eq_left hotherLt.le] using hotherRepSelected
    have hotherPairSelected :
        input.val.pairing otherRep ∈ selectedDarts :=
      (pairedDartSelection_pairing_iff input
        (planarPottsSortedSelectedDarts input selected)
        otherRep).mpr hotherSelected
    have hotherEq : otherRep =
        min chosen (input.val.pairing chosen) := by
      rcases hincident with hsource | htarget
      · have heq : otherRep = chosen :=
          hunique otherRep hotherSelected hsource
        rw [heq]
        exact (min_eq_left
          (by
            rw [← heq]
            exact hotherLt.le)).symm
      · have heq : input.val.pairing otherRep = chosen :=
          hunique (input.val.pairing otherRep)
            hotherPairSelected htarget
        calc
          otherRep = min otherRep (input.val.pairing otherRep) :=
            (min_eq_left hotherLt.le).symm
          _ = min (input.val.pairing otherRep)
                (input.val.pairing
                  (input.val.pairing otherRep)) := by
              rw [input.property.1.2.1]
              exact min_comm _ _
          _ = min chosen (input.val.pairing chosen) := by rw [heq]
    apply planarPottsSortedRepresentative_injective input
    exact hotherEq.trans hrep'.symm

/-- The official public flow term vanishes when its paired-dart lift
has selected degree one at a rotation vertex. -/
theorem planarPottsSorted_flowSupportCoefficient_eq_zero_of_selectedDart_degreeOne
    (input : PlanarPottsInput) (q : ℤ)
    (selected : Finset
      (Fin (planarPottsSortedEdgeRepresentatives input.val).length))
    (vertexDart : Fin input.val.dartCount)
    (hdegree : HasSelectedDartDegreeOneAt input
      (pairedDartSelection input
        (planarPottsSortedSelectedDarts input selected))
      vertexDart) :
    flowSupportCoefficient q (planarPottsSubsetGraphicRank input)
      (planarPottsSortedSelectedDarts input selected) = 0 := by
  obtain ⟨edge, hedge, hends, hunique⟩ :=
    sorted_degreeOne_of_selectedDart_degreeOne input selected
      vertexDart hdegree
  exact planarPottsSorted_flowSupportCoefficient_eq_zero_of_degreeOne
    input q selected edge _ hedge hends hunique

/-- A nonzero official E5 flow term selects every edge of each named
red replacement path or none. The selected set is indexed by the
official sorted output edge occurrences. -/
theorem radialE5PublicSelectedRedPath_all_or_none_of_nonzero_flow
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (q : ℤ)
    (selectedEdges : Finset (Fin
      (planarPottsSortedEdgeRepresentatives
        (radialSourceE5Input source k hk).val).length))
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (hnonzero :
      flowSupportCoefficient q
        (planarPottsSubsetGraphicRank (radialSourceE5Input source k hk))
        (planarPottsSortedSelectedDarts
          (radialSourceE5Input source k hk) selectedEdges) ≠ 0) :
    (∀ position : Fin
      (pottsE5RedPathLength k source.val.edgeCount - 1 + 1),
      radialE5RedPathEdgeRepresentative source k hk redSite position ∈
        planarPottsSortedSelectedDarts
          (radialSourceE5Input source k hk) selectedEdges) ∨
      (∀ position : Fin
        (pottsE5RedPathLength k source.val.edgeCount - 1 + 1),
        radialE5RedPathEdgeRepresentative source k hk redSite position ∉
          planarPottsSortedSelectedDarts
            (radialSourceE5Input source k hk) selectedEdges) := by
  apply radialE5PublicSelectedRedPath_representatives_all_or_none
    source k hk selectedEdges redSite
  intro step hdegree
  exact hnonzero
    (planarPottsSorted_flowSupportCoefficient_eq_zero_of_selectedDart_degreeOne
      (radialSourceE5Input source k hk) q selectedEdges
      (radialE5RedBlockRoot source k hk redSite step) hdegree)

/-- The same conclusion directly in the official sorted output
edge-occurrence indices. -/
theorem radialE5PublicSelectedRedPath_indices_all_or_none_of_nonzero_flow
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (q : ℤ)
    (selectedEdges : Finset (Fin
      (planarPottsSortedEdgeRepresentatives
        (radialSourceE5Input source k hk).val).length))
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (hnonzero :
      flowSupportCoefficient q
        (planarPottsSubsetGraphicRank (radialSourceE5Input source k hk))
        (planarPottsSortedSelectedDarts
          (radialSourceE5Input source k hk) selectedEdges) ≠ 0) :
    (∀ position : Fin
      (pottsE5RedPathLength k source.val.edgeCount - 1 + 1),
      radialE5RedPathEdgeIndex source k hk redSite position ∈
        selectedEdges) ∨
      (∀ position : Fin
        (pottsE5RedPathLength k source.val.edgeCount - 1 + 1),
        radialE5RedPathEdgeIndex source k hk redSite position ∉
          selectedEdges) := by
  rcases radialE5PublicSelectedRedPath_all_or_none_of_nonzero_flow
      source k hk q selectedEdges redSite hnonzero with hall | hnone
  · left
    intro position
    exact (radialE5RedPathEdgeIndex_mem_iff source k hk
      selectedEdges redSite position).mpr (hall position)
  · right
    intro position hselected
    exact hnone position
      ((radialE5RedPathEdgeIndex_mem_iff source k hk
        selectedEdges redSite position).mp hselected)

end Undec.Core.Holant.Problem
