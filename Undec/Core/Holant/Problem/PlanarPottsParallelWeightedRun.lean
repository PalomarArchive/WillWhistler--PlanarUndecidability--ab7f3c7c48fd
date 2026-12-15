module

public import Undec.Core.Holant.Problem.PlanarPottsParallelWeightedValue

/-!
# Weighted all-edge parallel insertion fold

The fold state retains every original dart and pairing. A factor on
original colours therefore survives each public insertion unchanged,
while the selected old edge supplies one new local matrix factor.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped BigOperators

noncomputable def parallelStateWeightedValue
    (K : Type*) [CommRing K] (q : ℕ) (v : K)
    {root : PlanarPottsInput} (state : OriginalParallelState root)
    (extra : (Fin root.val.dartCount → Fin q) → K) : K :=
  pottsDartWeightedValue K q v state.input
    (fun colour => extra (fun dart => colour (state.oldDart dart)))

/-- One fold step adds the interaction for the selected original
edge occurrence, with every other original-colour factor preserved. -/
theorem parallelStateWeightedValue_step
    (K : Type*) [CommRing K] (q : ℕ) (v : K)
    {root : PlanarPottsInput} (state : OriginalParallelState root)
    (site : Fin root.val.dartCount)
    (extra : (Fin root.val.dartCount → Fin q) → K) :
    parallelStateWeightedValue K q v (state.step site) extra =
      parallelStateWeightedValue K q v state
        (fun rootColour =>
          pottsPointMatrix v (rootColour site)
            (rootColour (root.val.pairing site)) * extra rootColour) := by
  unfold parallelStateWeightedValue
  change pottsDartWeightedValue K q v
      (parallelInsertPlanarPottsInput state.input (state.oldDart site))
      (fun colour => extra (fun dart =>
        colour (pendantOldDart state.input.val (state.oldDart dart)))) = _
  rw [pottsDartWeightedValue_parallelInsert]
  congr 1
  funext colour
  have hpair := state.oldPairing site
  simp only [hpair, extendParallelColour_old]

/-- Every scheduled original edge contributes one matrix factor, even
if that edge is a loop or appears more than once in the schedule. -/
theorem parallelStateWeightedValue_run
    (K : Type*) [CommRing K] (q : ℕ) (v : K)
    {root : PlanarPottsInput} (state : OriginalParallelState root)
    (sites : List (Fin root.val.dartCount))
    (extra : (Fin root.val.dartCount → Fin q) → K) :
    parallelStateWeightedValue K q v
        (OriginalParallelState.run sites state) extra =
      parallelStateWeightedValue K q v state
        (fun rootColour =>
          (sites.map (fun site =>
            pottsPointMatrix v (rootColour site)
              (rootColour (root.val.pairing site)))).prod *
            extra rootColour) := by
  induction sites generalizing state with
  | nil =>
      simp [OriginalParallelState.run]
  | cons site rest ih =>
      rw [OriginalParallelState.run_cons, ih]
      rw [parallelStateWeightedValue_step]
      simp only [List.map_cons, List.prod_cons]
      congr 1
      funext rootColour
      ring

private theorem listProd_replicated
    {α K : Type*} [CommMonoid K]
    (sites : List α) (k : ℕ) (factor : α → K) :
    (((sites.flatMap (fun site => List.replicate k site)).map factor).prod) =
      (sites.map (fun site => factor site ^ k)).prod := by
  induction sites with
  | nil => simp
  | cons site rest ih =>
      simp [List.flatMap_cons, List.map_append, List.prod_append,
        List.prod_replicate, ih]

/-- The public schedule repeats every original undirected edge
representative exactly `k` times, in a sorted order whose choice does
not affect a commutative product. -/
theorem seriesSubdivisionSites_factor_prod
    (K : Type*) [CommMonoid K] (input : PlanarPottsInput)
    (k : ℕ) (factor : Fin input.val.dartCount → K) :
    ((seriesSubdivisionSites input k).map factor).prod =
      ∏ site ∈ planarPottsEdgeRepresentatives input.val,
        factor site ^ k := by
  classical
  let reps := planarPottsEdgeRepresentatives input.val
  calc
    ((seriesSubdivisionSites input k).map factor).prod =
        ((reps.sort (· ≤ ·)).map (fun site => factor site ^ k)).prod := by
      exact listProd_replicated (reps.sort (· ≤ ·)) k factor
    _ = (reps.toList.map (fun site => factor site ^ k)).prod :=
      ((Finset.sort_perm_toList reps (· ≤ ·)).map
        (fun site => factor site ^ k)).prod_eq
    _ = _ := Finset.prod_map_toList reps (fun site => factor site ^ k)

end Undec.Core.Holant.Problem
