module

public import Undec.Core.Holant.Problem.PlanarPottsParallelWeightedRun

/-!
# Fixed-scalar identity for the public all-edge parallel writer

The certified map writer adds `k` parallel copies to each original
edge. Each copied edge has the same endpoint spins as its original,
including loops and repeated edges. Their point weights multiply to
the effective edge weight `(1 + v)^(k + 1) - 1`.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped BigOperators

private theorem pottsPointMatrix_parallel_power
    {K : Type*} [CommRing K] {q : ℕ}
    (v : K) (k : ℕ) (first second : Fin q) :
    pottsPointMatrix v first second ^ (k + 1) =
      pottsPointMatrix ((1 + v) ^ (k + 1) - 1) first second := by
  by_cases h : first = second
  · simp only [pottsPointMatrix, ite_eq_left h]
    ring
  · simp [pottsPointMatrix, h]

/-- The public all-edge parallel thickening has the exact Potts value
of the original map at the effective edge weight. No field division,
nonzero parameter, or loop/bridge restriction is required. -/
theorem planarPottsQPointValue_parallelThickenAll
    (K : Type*) [CommRing K] (q : ℕ) (v : K)
    (input : PlanarPottsInput) (k : ℕ) :
    planarPottsQPointValue K q v
        (parallelThickenAllPlanarPottsInput input k) =
      planarPottsQPointValue K q
        ((1 + v) ^ (k + 1) - 1) input := by
  classical
  let reps := planarPottsEdgeRepresentatives input.val
  have hrun :
      parallelStateWeightedValue K q v
          (parallelThickenAllState input k) (fun _ => 1) =
        parallelStateWeightedValue K q v
          (OriginalParallelState.initial input)
          (fun colour =>
            ∏ site ∈ reps,
              pottsPointMatrix v
                (colour site) (colour (input.val.pairing site)) ^ k) := by
    unfold parallelThickenAllState
    rw [parallelStateWeightedValue_run]
    congr 1
    funext colour
    simp only [mul_one]
    exact seriesSubdivisionSites_factor_prod K input k
      (fun site => pottsPointMatrix v
        (colour site) (colour (input.val.pairing site)))
  calc
    planarPottsQPointValue K q v
        (parallelThickenAllPlanarPottsInput input k) =
      parallelStateWeightedValue K q v
        (parallelThickenAllState input k) (fun _ => 1) := by
          exact (pottsDartWeightedValue_one K q v
            (parallelThickenAllPlanarPottsInput input k)).symm
    _ = parallelStateWeightedValue K q v
          (OriginalParallelState.initial input)
          (fun colour =>
            ∏ site ∈ reps,
              pottsPointMatrix v
                (colour site) (colour (input.val.pairing site)) ^ k) := hrun
    _ = ∑ colour : Fin input.val.dartCount → Fin q,
          if ∀ dart, colour (input.val.rotation dart) = colour dart then
            (∏ dart ∈ reps,
              pottsPointMatrix v (colour dart)
                (colour (input.val.pairing dart))) *
              (∏ site ∈ reps,
                pottsPointMatrix v (colour site)
                  (colour (input.val.pairing site)) ^ k)
          else 0 := rfl
    _ = ∑ colour : Fin input.val.dartCount → Fin q,
          if ∀ dart, colour (input.val.rotation dart) = colour dart then
            ∏ dart ∈ reps,
              pottsPointMatrix v (colour dart)
                (colour (input.val.pairing dart)) ^ (k + 1)
          else 0 := by
            apply Finset.sum_congr rfl
            intro colour _
            by_cases hrot : ∀ dart,
                colour (input.val.rotation dart) = colour dart
            · rw [ite_eq_left hrot, ite_eq_left hrot, ← Finset.prod_mul_distrib]
              apply Finset.prod_congr rfl
              intro dart _
              rw [pow_succ]
              ring
            · simp [hrot]
    _ = ∑ colour : Fin input.val.dartCount → Fin q,
          if ∀ dart, colour (input.val.rotation dart) = colour dart then
            ∏ dart ∈ reps,
              pottsPointMatrix ((1 + v) ^ (k + 1) - 1)
                (colour dart) (colour (input.val.pairing dart))
          else 0 := by
            apply Finset.sum_congr rfl
            intro colour _
            by_cases hrot : ∀ dart,
                colour (input.val.rotation dart) = colour dart
            · rw [ite_eq_left hrot, ite_eq_left hrot]
              apply Finset.prod_congr rfl
              intro dart _
              exact pottsPointMatrix_parallel_power v k _ _
            · simp [hrot]
    _ = planarPottsQPointValue K q
          ((1 + v) ^ (k + 1) - 1) input := by
            simpa only [reps] using
              (planarPottsQPointValue_eq_dartSpinSum K q
                ((1 + v) ^ (k + 1) - 1) input).symm

end Undec.Core.Holant.Problem
