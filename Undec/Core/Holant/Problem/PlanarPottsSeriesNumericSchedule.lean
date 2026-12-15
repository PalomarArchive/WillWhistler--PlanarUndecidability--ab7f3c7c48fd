module

public import Undec.Core.Holant.Problem.PlanarPottsSeriesNumericFold
public import Undec.Core.Holant.Problem.PlanarPottsRepresentativeIndex

/-!
# Numeric schedule for the all-edge series writer

The physical schedule is computed from a framed pairing table by
scanning numeric darts in ascending order and retaining `d < α[d]`.
On certified maps this is exactly the sorted representative list used
by the plane-map writer, with each retained site repeated `k` times.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

/-- A total ascending scan of numeric smaller-dart representatives. -/
def numericSeriesRepresentatives (pairing : List ℕ) : List ℕ :=
  (List.range pairing.length).filter fun dart =>
    decide (dart < pairing[dart]?.getD 0)

/-- The total numeric site schedule, grouped by original edge. -/
def numericSeriesSites (pairing : List ℕ) (k : ℕ) : List ℕ :=
  (numericSeriesRepresentatives pairing).flatMap
    (List.replicate k)

theorem numericSeriesRepresentatives_correct
    (input : PlanarPottsInput) :
    numericSeriesRepresentatives (numericPottsTables input).2 =
      (planarPottsSortedEdgeRepresentatives input.val).map Fin.val := by
  classical
  let code := input.val
  have hrawSorted :
      (numericSeriesRepresentatives (numericPottsTables input).2).SortedLT := by
    unfold numericSeriesRepresentatives
    exact ((List.sortedLT_range
      (numericPottsTables input).2.length).pairwise.filter _).sortedLT
  have hrealSorted :
      ((planarPottsSortedEdgeRepresentatives code).map Fin.val).SortedLT := by
    exact (List.Pairwise.map Fin.val
      (fun a b h => h)
      (Finset.sortedLT_sort
        (planarPottsEdgeRepresentatives code)).pairwise).sortedLT
  apply hrawSorted.eq_of_mem_iff hrealSorted
  intro dart
  constructor
  · intro hmem
    obtain ⟨hrange, hpredicate⟩ :=
      List.mem_filter.mp hmem
    have hlt : dart < code.dartCount := by
      simpa [numericPottsTables, code] using
        (List.mem_range.mp hrange)
    let d : Fin code.dartCount := ⟨dart, hlt⟩
    have hpair :
        (numericPottsTables input).2[dart]?.getD 0 =
          (code.pairing d).val := by
      simp [numericPottsTables, code, d, hlt]
    have hsmall : d < code.pairing d := by
      have hnat : dart < (code.pairing d).val := by
        simpa only [hpair, decide_eq_true_eq] using hpredicate
      exact hnat
    apply List.mem_map.mpr
    refine ⟨d, ?_, rfl⟩
    simpa [planarPottsSortedEdgeRepresentatives,
      planarPottsEdgeRepresentatives] using hsmall
  · intro hmem
    obtain ⟨d, hreal, rfl⟩ := List.mem_map.mp hmem
    have hsmall : d < code.pairing d := by
      simpa [planarPottsSortedEdgeRepresentatives,
        planarPottsEdgeRepresentatives] using hreal
    apply List.mem_filter.mpr
    constructor
    · simpa only [numericPottsTables, List.length_ofFn,
        List.mem_range] using d.isLt
    · have hpair :
          (numericPottsTables input).2[d.val]?.getD 0 =
            (code.pairing d).val := by
        simp [numericPottsTables, code, d.isLt]
      simpa only [hpair, decide_eq_true_eq,
        Fin.lt_def] using hsmall

theorem numericSeriesSites_correct
    (input : PlanarPottsInput) (k : ℕ) :
    numericSeriesSites (numericPottsTables input).2 k =
      (seriesSubdivisionSites input k).map Fin.val := by
  rw [numericSeriesSites, numericSeriesRepresentatives_correct]
  simp only [seriesSubdivisionSites,
    planarPottsSortedEdgeRepresentatives,
    List.flatMap_map, List.map_flatMap, List.map_replicate]

end Undec.Core.Holant.Problem.Potts
