module

public import Undec.Core.Holant.Problem.PottsMedialLocalTensor
public import Mathlib.Tactic

/-!
# Expanding a variable-map product of medial sites

The contraction has one cable label at each source dart and one
`I + δe` tensor at each source edge. Expanding all sites chooses a
subset of edges on which the identity term is used. This step is
independent of a physical diagram writer and its planarity proof.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.TwoUnitPlane
open scoped Classical BigOperators

/-- The identity smoothing crosses the source edge. -/
def pottsMedialCrossingFactor
    {K : Type} [CommSemiring K] {d u : ℕ}
    (input : PlanarPottsInput)
    (label : Fin input.val.dartCount → (Fin u → Fin d))
    (representative : Fin input.val.dartCount) : K :=
  if label representative =
          label (input.val.rotation
            (input.val.pairing representative)) ∧
      label (input.val.rotation representative) =
          label (input.val.pairing representative)
  then 1 else 0

/-- The cup-cap smoothing returns at both source endpoints. -/
def pottsMedialReturnFactor
    {K : Type} [CommSemiring K] {d u : ℕ}
    (input : PlanarPottsInput)
    (label : Fin input.val.dartCount → (Fin u → Fin d))
    (representative : Fin input.val.dartCount) : K :=
  (if label representative =
      label (input.val.rotation representative) then 1 else 0) *
    (if label (input.val.rotation
          (input.val.pairing representative)) =
      label (input.val.pairing representative) then 1 else 0)

/-- The finite matrix contraction prescribed by the local medial
orientation, before constructing a planar palette code. -/
noncomputable def pottsMedialSiteContraction
    (K : Type) [Field K] (d u : ℕ)
    (input : PlanarPottsInput) : K :=
  ∑ label : Fin input.val.dartCount → (Fin u → Fin d),
    ∏ representative ∈ planarPottsEdgeRepresentatives input.val,
      matrixValue (F := K) (X := Fin u → Fin d)
        (1, (d : K) ^ u)
        (pottsMedialEdgeRow input label representative)
        (pottsMedialEdgeColumn input label representative)

/-- Each edge tensor is the sum of its crossing and return terms. -/
theorem pottsMedialSiteFactor_eq_add
    {K : Type} [Field K] (d u : ℕ)
    (input : PlanarPottsInput)
    (label : Fin input.val.dartCount → (Fin u → Fin d))
    (representative : Fin input.val.dartCount) :
    matrixValue (F := K) (X := Fin u → Fin d)
        (1, (d : K) ^ u)
        (pottsMedialEdgeRow input label representative)
        (pottsMedialEdgeColumn input label representative) =
      pottsMedialCrossingFactor input label representative +
        (d : K) ^ u *
          pottsMedialReturnFactor input label representative := by
  simpa only [pottsMedialCrossingFactor,
    pottsMedialReturnFactor, mul_assoc] using
    pottsMedialEdgePencil_apply (K := K) d u input label representative

/-- A fixed label assignment expands into the finite sum over
selected identity-smoothing edges. -/
theorem pottsMedialSiteProduct_eq_subsetSum
    {K : Type} [Field K] (d u : ℕ)
    (input : PlanarPottsInput)
    (label : Fin input.val.dartCount → (Fin u → Fin d)) :
    (∏ representative ∈ planarPottsEdgeRepresentatives input.val,
      matrixValue (F := K) (X := Fin u → Fin d)
        (1, (d : K) ^ u)
        (pottsMedialEdgeRow input label representative)
        (pottsMedialEdgeColumn input label representative)) =
    ∑ selected ∈ (planarPottsEdgeRepresentatives input.val).powerset,
      (∏ representative ∈ selected,
        pottsMedialCrossingFactor input label representative) *
      (∏ representative ∈
          planarPottsEdgeRepresentatives input.val \ selected,
        (d : K) ^ u *
          pottsMedialReturnFactor input label representative) := by
  classical
  simp_rw [pottsMedialSiteFactor_eq_add]
  rw [Finset.prod_add]

/-- The full contraction is a selected-edge sum of index contractions. -/
theorem pottsMedialSiteContraction_eq_subsetSum
    (K : Type) [Field K] (d u : ℕ)
    (input : PlanarPottsInput) :
    pottsMedialSiteContraction K d u input =
      ∑ selected ∈ (planarPottsEdgeRepresentatives input.val).powerset,
        ∑ label : Fin input.val.dartCount → (Fin u → Fin d),
          (∏ representative ∈ selected,
            pottsMedialCrossingFactor input label representative) *
          (∏ representative ∈
              planarPottsEdgeRepresentatives input.val \ selected,
            (d : K) ^ u *
              pottsMedialReturnFactor input label representative) := by
  classical
  unfold pottsMedialSiteContraction
  simp_rw [pottsMedialSiteProduct_eq_subsetSum]
  rw [Finset.sum_comm]

end Undec.Core.Holant.Problem
