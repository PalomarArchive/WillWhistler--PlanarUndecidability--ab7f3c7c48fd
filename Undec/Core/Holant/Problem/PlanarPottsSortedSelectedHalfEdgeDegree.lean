module

public import Undec.Core.Holant.Problem.FiniteMultigraphDirectedCyclePresentation
public import Undec.Core.Holant.Problem.FiniteMultigraphTwoRegularFlow
public import Undec.Core.Holant.Problem.PlanarPottsRadialE5BlueSelectedSorted
public import Mathlib.Tactic

/-!
# Selected edge-end degree at a public rotation orbit

Each selected sorted edge occurrence has two distinct physical darts.
Counting selected edge ends at a graph vertex therefore equals
counting selected paired darts in the corresponding public rotation
orbit, including both darts of a loop.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open EdgeOccurrenceGraph
open scoped Classical

namespace EdgeOccurrenceGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype V] in
private theorem selectedDartsAt_side_card
    (graph : EdgeOccurrenceGraph V E)
    (selected : Finset E) (vertex : V) (side : Bool) :
    ((graph.selectedDartsAt selected vertex).filter
      (fun dart => dart.2 = side)).card =
      (selected.filter (fun edge =>
        (if side then graph.target edge else graph.source edge) = vertex)).card := by
  classical
  apply Finset.card_bij (fun dart _ => dart.1)
  · intro ⟨edge, dartSide⟩ hdart
    have hmem := (Finset.mem_filter.mp hdart).1
    have hside := (Finset.mem_filter.mp hdart).2
    obtain ⟨hedge, hendpoint⟩ :=
      (graph.mem_selectedDartsAt_iff selected vertex edge dartSide).mp hmem
    change dartSide = side at hside
    subst dartSide
    exact Finset.mem_filter.mpr ⟨hedge, hendpoint⟩
  · intro ⟨first, firstSide⟩ hfirst ⟨second, secondSide⟩ hsecond heq
    have hfirstSide := (Finset.mem_filter.mp hfirst).2
    have hsecondSide := (Finset.mem_filter.mp hsecond).2
    apply Prod.ext
    · exact heq
    · exact hfirstSide.trans hsecondSide.symm
  · intro edge hedge
    have hselected := (Finset.mem_filter.mp hedge).1
    have hendpoint := (Finset.mem_filter.mp hedge).2
    refine ⟨(edge, side), ?_, rfl⟩
    apply Finset.mem_filter.mpr
    constructor
    · exact (graph.mem_selectedDartsAt_iff selected vertex edge side).mpr
        ⟨hselected, hendpoint⟩
    · rfl

omit [Fintype V] in
/-- The Bool-dart encoding and the source-plus-target definition
count the same selected edge ends; a loop contributes twice. -/
theorem selectedDartsAt_card_eq_selectedHalfEdgeDegree
    (graph : EdgeOccurrenceGraph V E)
    (selected : Finset E) (vertex : V) :
    (graph.selectedDartsAt selected vertex).card =
      graph.selectedHalfEdgeDegree selected vertex := by
  classical
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := graph.selectedDartsAt selected vertex)
    (t := (Finset.univ : Finset Bool))
    (f := Prod.snd) (by intro dart hdart; simp)
  rw [Fintype.sum_bool] at hsum
  rw [graph.selectedDartsAt_side_card selected vertex true,
    graph.selectedDartsAt_side_card selected vertex false] at hsum
  unfold selectedHalfEdgeDegree
  simpa [Nat.add_comm] using hsum

end EdgeOccurrenceGraph

local notation:max "SortedEdge" input:arg =>
  Fin (List.length (planarPottsSortedEdgeRepresentatives (Subtype.val input)))

local notation:max "sortedRepresentative" input:arg =>
  List.get (planarPottsSortedEdgeRepresentatives (Subtype.val input))

/-- The physical dart corresponding to one end of a sorted edge.
`false` denotes its lower representative, `true` its paired dart. -/
def sortedEdgeEndDart (input : PlanarPottsInput)
    (endName : SortedEdge input × Bool) : Fin input.val.dartCount :=
  if endName.2 then input.val.pairing (sortedRepresentative input endName.1)
  else sortedRepresentative input endName.1

/-- Selected paired darts lying in one canonical rotation orbit. -/
noncomputable def selectedPairedDartsAtOrbit
    (input : PlanarPottsInput)
    (selected : Finset (SortedEdge input))
    (vertex : Fin (planarPottsCanonicalVertexCount input)) :
    Finset (Fin input.val.dartCount) :=
  (pairedDartSelection input
    (selectedSortedRepresentativeDarts input selected)).filter
      (fun dart => canonicalOrbitIndex
        (input.val.rotationPermutation input.property.1) dart = vertex)

private theorem sortedRepresentative_lt_pairing
    (input : PlanarPottsInput) (edge : SortedEdge input) :
    sortedRepresentative input edge <
      input.val.pairing (sortedRepresentative input edge) := by
  let dart := sortedRepresentative input edge
  have hmem : dart ∈ planarPottsSortedEdgeRepresentatives input.val :=
    List.getElem_mem edge.isLt
  rw [planarPottsSortedEdgeRepresentatives, Finset.mem_sort] at hmem
  change dart < input.val.pairing dart
  simpa [planarPottsEdgeRepresentatives] using hmem

private theorem sortedRepresentative_ne_pairedRepresentative
    (input : PlanarPottsInput) (first second : SortedEdge input) :
    sortedRepresentative input first ≠
      input.val.pairing (sortedRepresentative input second) := by
  intro heq
  have hfirst := sortedRepresentative_lt_pairing input first
  have hsecond := sortedRepresentative_lt_pairing input second
  have hpair : input.val.pairing (sortedRepresentative input first) =
      sortedRepresentative input second := by
    rw [heq, input.property.1.2.1]
  rw [hpair] at hfirst
  rw [← heq] at hsecond
  exact (lt_asymm hfirst hsecond)

/-- Distinct named edge ends yield distinct physical darts. -/
theorem sortedEdgeEndDart_injective (input : PlanarPottsInput) :
    Function.Injective (sortedEdgeEndDart input) := by
  intro ⟨first, firstSide⟩ ⟨second, secondSide⟩ heq
  have hrepInjective : Function.Injective (sortedRepresentative input) :=
    planarPottsSortedRepresentative_injective input
  have hpairInjective : Function.Injective input.val.pairing := by
    intro a b hab
    calc
      a = input.val.pairing (input.val.pairing a) :=
        (input.property.1.2.1 a).symm
      _ = input.val.pairing (input.val.pairing b) :=
        congrArg input.val.pairing hab
      _ = b := input.property.1.2.1 b
  cases firstSide <;> cases secondSide
  · apply Prod.ext
    · exact hrepInjective (by simpa [sortedEdgeEndDart] using heq)
    · rfl
  · have hcross : sortedRepresentative input first =
        input.val.pairing (sortedRepresentative input second) := by
        simpa [sortedEdgeEndDart] using heq
    exact False.elim
      (sortedRepresentative_ne_pairedRepresentative input first second hcross)
  · have hcross : sortedRepresentative input second =
        input.val.pairing (sortedRepresentative input first) := by
        simpa [sortedEdgeEndDart] using heq.symm
    exact False.elim
      (sortedRepresentative_ne_pairedRepresentative input second first hcross)
  · apply Prod.ext
    · exact hrepInjective (hpairInjective
        (by simpa [sortedEdgeEndDart] using heq))
    · rfl

/-- The physical selected darts at a rotation orbit are exactly the
image of the selected named edge ends at the corresponding graph
vertex. -/
theorem selectedPairedDartsAtOrbit_eq_edgeEnds_image
    (input : PlanarPottsInput)
    (selected : Finset (SortedEdge input))
    (vertex : Fin (planarPottsCanonicalVertexCount input)) :
    selectedPairedDartsAtOrbit input selected vertex =
      ((planarPottsSortedOccurrenceGraph input).selectedDartsAt
        selected vertex).image (sortedEdgeEndDart input) := by
  classical
  let graph := planarPottsSortedOccurrenceGraph input
  let rotation := input.val.rotationPermutation input.property.1
  ext dart
  constructor
  · intro hdart
    have hselected : dart ∈ pairedDartSelection input
        (selectedSortedRepresentativeDarts input selected) :=
      (Finset.mem_filter.mp hdart).1
    have hvertex : canonicalOrbitIndex rotation dart = vertex :=
      (Finset.mem_filter.mp hdart).2
    have hmin : min dart (input.val.pairing dart) ∈
        selectedSortedRepresentativeDarts input selected := by
      simpa [pairedDartSelection] using hselected
    obtain ⟨edge, hedge, hrepEq⟩ := Finset.mem_image.mp hmin
    rcases le_total dart (input.val.pairing dart) with hle | hle
    · have hrep : sortedRepresentative input edge = dart :=
        hrepEq.trans (min_eq_left hle)
      have hend : (edge, false) ∈ graph.selectedDartsAt
          selected vertex := by
        apply (graph.mem_selectedDartsAt_iff selected vertex edge false).mpr
        constructor
        · exact hedge
        · change graph.source edge = vertex
          change canonicalOrbitIndex rotation
            (sortedRepresentative input edge) = vertex
          rw [hrep]
          exact hvertex
      exact Finset.mem_image.mpr ⟨(edge, false), hend, hrep⟩
    · have hrep : sortedRepresentative input edge =
          input.val.pairing dart :=
        hrepEq.trans (min_eq_right hle)
      have hpartner : input.val.pairing
          (sortedRepresentative input edge) = dart := by
        rw [hrep, input.property.1.2.1]
      have hend : (edge, true) ∈ graph.selectedDartsAt
          selected vertex := by
        apply (graph.mem_selectedDartsAt_iff selected vertex edge true).mpr
        constructor
        · exact hedge
        · change graph.target edge = vertex
          change canonicalOrbitIndex rotation
            (input.val.pairing (sortedRepresentative input edge)) = vertex
          rw [hpartner]
          exact hvertex
      exact Finset.mem_image.mpr ⟨(edge, true), hend, hpartner⟩
  · intro himage
    obtain ⟨⟨edge, side⟩, hend, rfl⟩ := Finset.mem_image.mp himage
    have hedgeAndOrbit :=
      (graph.mem_selectedDartsAt_iff selected vertex edge side).mp hend
    have hrepSelected :=
      (pairedDartSelection_sortedRepresentative_iff input selected edge).mpr
        hedgeAndOrbit.1
    cases side with
    | false =>
        apply Finset.mem_filter.mpr
        constructor
        · simpa [sortedEdgeEndDart] using hrepSelected
        · change canonicalOrbitIndex rotation
            (sortedRepresentative input edge) = vertex
          exact hedgeAndOrbit.2
    | true =>
        have hpartnerSelected : input.val.pairing
            (sortedRepresentative input edge) ∈ pairedDartSelection input
              (selectedSortedRepresentativeDarts input selected) :=
          (pairedDartSelection_pairing_iff input
            (selectedSortedRepresentativeDarts input selected)
            (sortedRepresentative input edge)).mpr hrepSelected
        apply Finset.mem_filter.mpr
        constructor
        · simpa [sortedEdgeEndDart] using hpartnerSelected
        · change canonicalOrbitIndex rotation
            (input.val.pairing (sortedRepresentative input edge)) = vertex
          exact hedgeAndOrbit.2

/-- The selected half-edge degree of the actual sorted occurrence
graph equals the number of physical selected paired darts at the
corresponding rotation-orbit vertex. -/
theorem planarPottsSorted_selectedHalfEdgeDegree_eq_selectedOrbit_card
    (input : PlanarPottsInput)
    (selected : Finset (SortedEdge input))
    (vertex : Fin (planarPottsCanonicalVertexCount input)) :
    (planarPottsSortedOccurrenceGraph input).selectedHalfEdgeDegree
      selected vertex =
    (selectedPairedDartsAtOrbit input selected vertex).card := by
  let graph := planarPottsSortedOccurrenceGraph input
  calc
    graph.selectedHalfEdgeDegree selected vertex =
        (graph.selectedDartsAt selected vertex).card :=
          (graph.selectedDartsAt_card_eq_selectedHalfEdgeDegree
            selected vertex).symm
    _ = ((graph.selectedDartsAt selected vertex).image
          (sortedEdgeEndDart input)).card :=
            (Finset.card_image_of_injective _
              (sortedEdgeEndDart_injective input)).symm
    _ = (selectedPairedDartsAtOrbit input selected vertex).card := by
          rw [selectedPairedDartsAtOrbit_eq_edgeEnds_image]

theorem planarPottsSorted_selectedHalfEdgeDegree_eq_pairedDartFilter_card
    (input : PlanarPottsInput)
    (selected : Finset (SortedEdge input))
    (vertex : Fin (planarPottsCanonicalVertexCount input)) :
    (planarPottsSortedOccurrenceGraph input).selectedHalfEdgeDegree
      selected vertex =
    ((pairedDartSelection input
      (selectedSortedRepresentativeDarts input selected)).filter
        (fun dart => canonicalOrbitIndex
          (input.val.rotationPermutation input.property.1) dart = vertex)).card := by
  exact planarPottsSorted_selectedHalfEdgeDegree_eq_selectedOrbit_card
    input selected vertex

end Undec.Core.Holant.Problem
