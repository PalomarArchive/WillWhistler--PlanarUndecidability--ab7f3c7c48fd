module

public import Undec.Core.Holant.Problem.PlanarPottsPartialBoundaryRank
public import Undec.Core.Holant.Problem.PlanarPottsFixedFieldPoint
public import Undec.Core.Holant.Problem.PlanarPottsRepresentativeCount
public import Mathlib.Tactic

/-!
# The abstract medial smoothing sum at Potts weight one

At a source edge, the selected primal state uses the identity smoothing
with coefficient one; the other state uses the cup-cap smoothing with
coefficient `δ`. The loops in a selected state are exactly the orbits of
the source rotation followed by its selected partial pairing. This file
proves the resulting finite-sum identity, independently of any physical
medial query or palette gadget.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source.Permutation
open scoped Classical BigOperators

/-- The abstract closed loop value of the medial `I + δ e` state sum.
An unselected primal edge contributes one factor of `δ`, as does each
boundary loop of the selected spanning ribbon subgraph. -/
noncomputable def planarPottsMedialSmoothingSum
    (K : Type*) [CommRing K] (δ : K)
    (input : PlanarPottsInput) : K :=
  ∑ selected ∈ (planarPottsEdgeRepresentatives input.val).powerset,
    δ ^ (input.val.edgeCount - selected.card +
      orbitCount
        (input.val.rotationPermutation input.property.1 *
          planarPottsPartialPairing input.val input.property.1 selected))

/-- Planar Euler converts each medial smoothing state into the
weight-one Fortuin–Kasteleyn state with the exact global scalar.
The equation is cross-multiplied, so it requires no nonzero hypothesis
on `δ`; nonzero is needed only for later recovery by division. -/
theorem planarPottsMedialSmoothingSum_eq_pottsPoint
    (K : Type*) [CommRing K] (δ : K) (q : ℕ)
    (hq : (q : K) = δ ^ 2)
    (input : PlanarPottsInput) :
    δ ^ input.val.vertexCount *
      planarPottsMedialSmoothingSum K δ input =
      δ ^ input.val.edgeCount *
        planarPottsQPointValue K q 1 input := by
  classical
  rw [planarPottsMedialSmoothingSum,
    planarPottsQPointValue_eq_componentSum]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro selected hselected
  have hsubset : selected ⊆
      planarPottsEdgeRepresentatives input.val :=
    Finset.mem_powerset.mp hselected
  have hcard : selected.card ≤ input.val.edgeCount := by
    calc
      selected.card ≤
          (planarPottsEdgeRepresentatives input.val).card :=
        Finset.card_le_card hsubset
      _ = input.val.edgeCount :=
        planarPottsEdgeRepresentatives_card_eq_edgeCount
          input.val input.property.1
  have hboundary :=
    planarPottsPartialBoundaryOrbitCount input selected hsubset
  have hexponent :
      input.val.vertexCount +
        (input.val.edgeCount - selected.card +
          orbitCount
            (input.val.rotationPermutation input.property.1 *
              planarPottsPartialPairing input.val input.property.1
                selected)) =
      input.val.edgeCount +
        2 * planarPottsSubsetComponentCount input selected := by
    have hboundaryNat :
        orbitCount
          (input.val.rotationPermutation input.property.1 *
            planarPottsPartialPairing input.val input.property.1
              selected) + input.val.vertexCount =
        2 * planarPottsSubsetComponentCount input selected +
          selected.card := by
      dsimp only at hboundary
      exact_mod_cast hboundary
    omega
  simp only [one_pow, mul_one]
  calc
    δ ^ input.val.vertexCount *
        δ ^ (input.val.edgeCount - selected.card +
          orbitCount
            (input.val.rotationPermutation input.property.1 *
              planarPottsPartialPairing input.val input.property.1
                selected)) =
      δ ^ (input.val.vertexCount +
        (input.val.edgeCount - selected.card +
          orbitCount
            (input.val.rotationPermutation input.property.1 *
              planarPottsPartialPairing input.val input.property.1
                selected))) := by
      exact (pow_add δ _ _).symm
    _ = δ ^ (input.val.edgeCount +
          2 * planarPottsSubsetComponentCount input selected) := by
      rw [hexponent]
    _ = δ ^ input.val.edgeCount *
          (q : K) ^ planarPottsSubsetComponentCount input selected := by
      rw [pow_add, hq, pow_mul]

/-- The fixed cable width `u` has loop value `d^u` and Potts spin
count `d^(2u)`. This is the scalar identity needed by the P9 medial
query, before identifying its physical closed value with the sum. -/
theorem planarPottsMedialSmoothingSum_cable
    (K : Type*) [CommRing K] (d u : ℕ)
    (input : PlanarPottsInput) :
    ((d : K) ^ u) ^ input.val.vertexCount *
      planarPottsMedialSmoothingSum K ((d : K) ^ u) input =
      ((d : K) ^ u) ^ input.val.edgeCount *
        planarPottsQPointValue K (d ^ (2 * u)) 1 input := by
  apply planarPottsMedialSmoothingSum_eq_pottsPoint
  simp only [Nat.cast_pow]
  rw [← pow_mul]
  congr 1
  omega

end Undec.Core.Holant.Problem
