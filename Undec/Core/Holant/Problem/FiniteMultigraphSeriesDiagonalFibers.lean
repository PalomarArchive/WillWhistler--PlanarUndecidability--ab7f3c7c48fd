module

public import Undec.Core.Holant.Problem.FiniteMultigraphSeriesDiagonalExponent
public import Undec.Core.Holant.Problem.TutteDiagonalOnePathBase
public import Undec.Core.Holant.Source.FiniteProductSubsetWeightedChoices

/-!
# Fibre interpretation of selected series paths

The finite-product choice equivalence sends a selected set of path
edges to one selected-position subset per original edge. This file
identifies full coordinates and incomplete-path weights under that
equivalence. It is graph independent apart from the path labels.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.EdgeOccurrenceGraph

open Undec.Core.Holant.Source
open Polynomial

variable {E : Type*} [Fintype E] [DecidableEq E]

theorem fullCoordinateSet_productSubsetFiber_eq_fullPaths
    (k : ℕ) (selected : Finset (SeriesEdge E k)) :
    fullCoordinateSet (productSubsetFiber selected) =
      fullPaths k selected := by
  classical
  ext edge
  simp only [fullCoordinateSet, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact (mem_fullPaths_iff_productSubsetFiber_univ
    k selected edge).symm

/-- The polynomial weight of the independent path-fibre choices is
exactly the power specified by the sum of incomplete-path gaps. -/
theorem coordinateChoiceWeight_productSubsetFiber
    (k : ℕ) (selected : Finset (SeriesEdge E k)) :
    coordinateChoiceWeight
        (fun positions : Finset (Fin (k + 1)) =>
          (X - C (1 : ℤ)) ^ (k - positions.card))
        (productSubsetFiber selected) =
      (X - C (1 : ℤ)) ^
        seriesIncompleteExponent k selected := by
  classical
  unfold coordinateChoiceWeight seriesIncompleteExponent
  calc
    (∏ edge : E,
      if productSubsetFiber selected edge = Finset.univ then
        (1 : Polynomial ℤ)
      else (X - C 1) ^ (k -
        (productSubsetFiber selected edge).card)) =
      ∏ edge : E,
        (X - C (1 : ℤ)) ^
          (if edge ∈ fullPaths k selected then 0
           else k - (productSubsetFiber selected edge).card) := by
              apply Finset.prod_congr rfl
              intro edge _
              by_cases hfull : edge ∈ fullPaths k selected
              · have hfiber := (mem_fullPaths_iff_productSubsetFiber_univ
                  k selected edge).mp hfull
                simp [hfull, hfiber]
              · have hfiber := (mem_fullPaths_iff_productSubsetFiber_univ
                  k selected edge).not.mp hfull
                simp [hfull, hfiber]
    _ = (X - C (1 : ℤ)) ^
          (∑ edge : E,
            if edge ∈ fullPaths k selected then 0
            else k - (productSubsetFiber selected edge).card) := by
              rw [Finset.prod_pow_eq_pow_sum]

end Undec.Core.Holant.Problem.EdgeOccurrenceGraph
