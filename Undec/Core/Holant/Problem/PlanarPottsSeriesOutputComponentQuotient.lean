module

public import Undec.Core.Holant.Problem.PlanarPottsSeriesOutputClassifiedPairs
public import Undec.Core.Holant.Source.FiniteRelationSurjectiveQuotient

/-!
# Public stretched Potts components versus the abstract series graph

Select output darts by original sorted edge occurrence and path-edge
position. The public dart quotient is equivalent to the component
quotient of the abstract edge-occurrence series graph for every
selected subset. No simplicity, nonloop, or bridge restriction enters.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open EdgeOccurrenceGraph

/-- Convert a selected set of abstract path edges into the exact
public smaller-dart representatives of those output paired edges. -/
def seriesOutputSelectedDarts
    (input : PlanarPottsInput) (k : ℕ)
    (selected : Finset (SeriesEdge
      (Fin (planarPottsSortedEdgeRepresentatives input.val).length) k)) :
    Finset
      (Fin (seriesSubdivideAllPlanarPottsInput input k).val.dartCount) :=
  selected.image
    (fun pair => seriesOutputRepresentative input k pair.1 pair.2)

theorem seriesOutputSelectedDarts_card
    (input : PlanarPottsInput) (k : ℕ)
    (selected : Finset (SeriesEdge
      (Fin (planarPottsSortedEdgeRepresentatives input.val).length) k)) :
    (seriesOutputSelectedDarts input k selected).card = selected.card := by
  exact Finset.card_image_of_injective selected
    (seriesOutputRepresentative_injective input k)

private theorem seriesOutputPair_selectedPath
    (input : PlanarPottsInput) (k : ℕ)
    (selected : Finset (SeriesEdge
      (Fin (planarPottsSortedEdgeRepresentatives input.val).length) k))
    (edge : Fin (planarPottsSortedEdgeRepresentatives input.val).length)
    (position : Fin (k + 1))
    (hselected : (edge, position) ∈ selected) :
    Relation.EqvGen
      (((planarPottsSortedOccurrenceGraph input).seriesStretch k).selectedStep
        selected)
      (seriesOutputDartVertex input k
        (seriesOutputRepresentative input k edge position))
      (seriesOutputDartVertex input k
        ((seriesSubdivideAllPlanarPottsInput input k).val.pairing
          (seriesOutputRepresentative input k edge position))) := by
  have hclass := seriesOutputClassifiedPair input k edge position
  dsimp only at hclass
  by_cases hzero : position.val = 0
  · rw [ite_eq_left hzero] at hclass
    rw [hclass.1, hclass.2]
    exact Relation.EqvGen.rel _ _
      ⟨(edge, position), hselected, rfl, rfl⟩
  · rw [ite_eq_right hzero] at hclass
    rw [hclass.1, hclass.2]
    exact Relation.EqvGen.symm _ _
      (Relation.EqvGen.rel _ _
        ⟨(edge, position), hselected, rfl, rfl⟩)

private theorem seriesOutputStep_forward
    (input : PlanarPottsInput) (k : ℕ)
    (selected : Finset (SeriesEdge
      (Fin (planarPottsSortedEdgeRepresentatives input.val).length) k))
    (first second : Fin
      (seriesSubdivideAllPlanarPottsInput input k).val.dartCount)
    (hstep : pottsSubsetStep
      (seriesSubdivideAllPlanarPottsInput input k)
      (seriesOutputSelectedDarts input k selected) first second) :
    Relation.EqvGen
      (((planarPottsSortedOccurrenceGraph input).seriesStretch k).selectedStep
        selected)
      (seriesOutputDartVertex input k first)
      (seriesOutputDartVertex input k second) := by
  rcases hstep with hrotation | ⟨hselected, hpair⟩
  · subst second
    rw [seriesOutputDartVertex_rotation]
    exact Relation.EqvGen.refl _
  · subst second
    obtain ⟨⟨edge, position⟩, hedge, hrep⟩ :=
      Finset.mem_image.mp hselected
    subst first
    exact seriesOutputPair_selectedPath input k selected
      edge position hedge

private theorem seriesOutputStep_backward
    (input : PlanarPottsInput) (k : ℕ)
    (selected : Finset (SeriesEdge
      (Fin (planarPottsSortedEdgeRepresentatives input.val).length) k))
    (first second : SeriesVertex
      (Fin (planarPottsCanonicalVertexCount input))
      (Fin (planarPottsSortedEdgeRepresentatives input.val).length) k)
    (hstep :
      ((planarPottsSortedOccurrenceGraph input).seriesStretch k).selectedStep
        selected first second) :
    ∃ a b : Fin
        (seriesSubdivideAllPlanarPottsInput input k).val.dartCount,
      seriesOutputDartVertex input k a = first ∧
      seriesOutputDartVertex input k b = second ∧
      Relation.EqvGen
        (pottsSubsetStep
          (seriesSubdivideAllPlanarPottsInput input k)
          (seriesOutputSelectedDarts input k selected)) a b := by
  obtain ⟨⟨edge, position⟩, hedge, hsource, htarget⟩ := hstep
  let representative := seriesOutputRepresentative input k edge position
  let partner :=
    (seriesSubdivideAllPlanarPottsInput input k).val.pairing representative
  have hmember : representative ∈
      seriesOutputSelectedDarts input k selected :=
    Finset.mem_image.mpr ⟨(edge, position), hedge, rfl⟩
  have hpair : Relation.EqvGen
      (pottsSubsetStep
        (seriesSubdivideAllPlanarPottsInput input k)
        (seriesOutputSelectedDarts input k selected))
      representative partner :=
    Relation.EqvGen.rel _ _ (Or.inr ⟨hmember, rfl⟩)
  have hclass := seriesOutputClassifiedPair input k edge position
  dsimp only at hclass
  by_cases hzero : position.val = 0
  · rw [ite_eq_left hzero] at hclass
    exact ⟨representative, partner,
      hclass.1.trans hsource.symm,
      hclass.2.trans htarget.symm, hpair⟩
  · rw [ite_eq_right hzero] at hclass
    exact ⟨partner, representative,
      hclass.2.trans hsource.symm,
      hclass.1.trans htarget.symm,
      Relation.EqvGen.symm _ _ hpair⟩

/-- Exact selected-component quotient for the official public
all-edge series writer. -/
@[no_expose]
noncomputable def seriesOutputComponentEquiv
    (input : PlanarPottsInput) (k : ℕ)
    (selected : Finset (SeriesEdge
      (Fin (planarPottsSortedEdgeRepresentatives input.val).length) k)) :
    Quotient (pottsSubsetSetoid
      (seriesSubdivideAllPlanarPottsInput input k)
      (seriesOutputSelectedDarts input k selected)) ≃
    Quotient
      (((planarPottsSortedOccurrenceGraph input).seriesStretch k).selectedSetoid
        selected) :=
  FiniteRelation.closureQuotientEquivOfSurjective
    (pottsSubsetStep
      (seriesSubdivideAllPlanarPottsInput input k)
      (seriesOutputSelectedDarts input k selected))
    (((planarPottsSortedOccurrenceGraph input).seriesStretch k).selectedStep
      selected)
    (seriesOutputDartVertex input k)
    (seriesOutputDartVertex_surjective input k)
    (seriesOutputStep_forward input k selected)
    (seriesOutputStep_backward input k selected)
    (seriesOutputDartVertex_fibre_connected input k
      (seriesOutputSelectedDarts input k selected))

/-- Equality of public stretched-map and abstract series-graph
component counts for every chosen set of path edges. -/
theorem seriesOutput_componentCount_eq
    (input : PlanarPottsInput) (k : ℕ)
    (selected : Finset (SeriesEdge
      (Fin (planarPottsSortedEdgeRepresentatives input.val).length) k)) :
    planarPottsSubsetComponentCount
        (seriesSubdivideAllPlanarPottsInput input k)
        (seriesOutputSelectedDarts input k selected) =
      ((planarPottsSortedOccurrenceGraph input).seriesStretch k).componentCount
        selected := by
  classical
  exact Fintype.card_congr (seriesOutputComponentEquiv input k selected)

end Undec.Core.Holant.Problem
