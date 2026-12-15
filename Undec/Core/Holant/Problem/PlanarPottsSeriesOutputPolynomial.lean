module

public import Undec.Core.Holant.Problem.PlanarPottsSeriesOutputComponentQuotient
public import Undec.Core.Holant.Problem.PlanarPottsSubsetComponents

/-!
# Fortuin–Kasteleyn sum of the public series output

The output-representative bijection reindexes every public selected
paired-edge subset by original sorted edge occurrence and path-edge
position. The component quotient supplies the exact abstract series
graph exponent, including partial paths and zero stretch.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open EdgeOccurrenceGraph
open Polynomial

theorem seriesOutputRepresentative_image_univ
    (input : PlanarPottsInput) (k : ℕ) :
    (Finset.univ : Finset (SeriesEdge
      (Fin (planarPottsSortedEdgeRepresentatives input.val).length) k)).image
        (fun pair => seriesOutputRepresentative input k pair.1 pair.2) =
      planarPottsEdgeRepresentatives
        (seriesSubdivideAllPlanarPottsInput input k).val := by
  ext dart
  constructor
  · intro hmem
    obtain ⟨pair, _, rfl⟩ := Finset.mem_image.mp hmem
    exact seriesOutputRepresentative_mem input k pair.1 pair.2
  · intro hmem
    obtain ⟨pair, hpair⟩ :=
      (seriesOutputRepresentativeSubtype_bijective input k).2
        ⟨dart, hmem⟩
    refine Finset.mem_image.mpr ⟨pair, Finset.mem_univ _, ?_⟩
    exact congrArg Subtype.val hpair

theorem seriesOutputSelectedDarts_powerset
    (input : PlanarPottsInput) (k : ℕ) :
    (planarPottsEdgeRepresentatives
      (seriesSubdivideAllPlanarPottsInput input k).val).powerset =
    (Finset.univ : Finset (SeriesEdge
      (Fin (planarPottsSortedEdgeRepresentatives input.val).length) k)).powerset.image
        (seriesOutputSelectedDarts input k) := by
  rw [← seriesOutputRepresentative_image_univ input k,
    Finset.powerset_image]
  rfl

/-- The public stretched-map Potts polynomial is the subset sum on
the abstract series graph, with no hidden edge-order identification. -/
theorem planarPottsQPolynomial_seriesOutput_eq_graphComponentSum
    (q : ℕ) (input : PlanarPottsInput) (k : ℕ) :
    planarPottsQPolynomial q (seriesSubdivideAllPlanarPottsInput input k) =
      ∑ selected : Finset (SeriesEdge
          (Fin (planarPottsSortedEdgeRepresentatives input.val).length) k),
        C ((q ^
          ((planarPottsSortedOccurrenceGraph input).seriesStretch k).componentCount
            selected : ℕ) : ℤ) * X ^ selected.card := by
  classical
  rw [planarPottsQPolynomial_eq_componentSum,
    seriesOutputSelectedDarts_powerset]
  rw [Finset.sum_image]
  · simp only [Finset.powerset_univ]
    apply Finset.sum_congr rfl
    intro selected _
    rw [seriesOutput_componentCount_eq,
      seriesOutputSelectedDarts_card]
  · exact Finset.image_injOn_powerset_of_injOn
      (fun _ _ _ _ heq => seriesOutputRepresentative_injective input k heq)

end Undec.Core.Holant.Problem
