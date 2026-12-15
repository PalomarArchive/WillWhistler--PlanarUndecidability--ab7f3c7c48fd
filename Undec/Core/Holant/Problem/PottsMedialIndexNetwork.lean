module

public import Undec.Core.Holant.Problem.PottsMedialOrbitLabelSum
public import Undec.Core.Holant.Problem.PlanarPottsMedialSmoothingSum
public import Mathlib.Tactic

/-!
# Variable-map medial index network

A smoothing state chooses one subset of the public paired edge
occurrences. Each dart then carries one width-`u` cable label, with
equality along the cycles of the selected partial pairing followed by
vertex rotation. The finite index sum has one independent cable label
per boundary loop. This proves the variable-map tensor-index value;
identifying it with a physical closed palette code remains separate.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source.Permutation
open scoped Classical BigOperators

/-- The closed equality-wire value of one selected smoothing state. -/
noncomputable def pottsMedialStateWireValue
    (K : Type*) [CommSemiring K] (d u : ℕ)
    (input : PlanarPottsInput)
    (selected : Finset (Fin input.val.dartCount)) : K :=
  let permutation :=
    input.val.rotationPermutation input.property.1 *
      planarPottsPartialPairing input.val input.property.1 selected
  ∑ label : Fin input.val.dartCount → (Fin u → Fin d),
    ∏ dart : Fin input.val.dartCount,
      if label (permutation dart) = label dart then 1 else 0

/-- The state has one free width-`u` cable label per cycle of the
selected medial boundary permutation. -/
theorem pottsMedialStateWireValue_eq_loopPower
    (K : Type*) [CommSemiring K] (d u : ℕ)
    (input : PlanarPottsInput)
    (selected : Finset (Fin input.val.dartCount)) :
    pottsMedialStateWireValue K d u input selected =
      ((d : K) ^ u) ^
        orbitCount
          (input.val.rotationPermutation input.property.1 *
            planarPottsPartialPairing input.val input.property.1 selected) := by
  classical
  unfold pottsMedialStateWireValue
  rw [pottsMedialEqualityWireSum]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

/-- The finite medial index network before a physical palette writer. -/
noncomputable def pottsMedialIndexNetworkValue
    (K : Type*) [CommSemiring K] (d u : ℕ)
    (input : PlanarPottsInput) : K :=
  ∑ selected ∈ (planarPottsEdgeRepresentatives input.val).powerset,
    ((d : K) ^ u) ^ (input.val.edgeCount - selected.card) *
      pottsMedialStateWireValue K d u input selected

/-- Expanding the physical `I + δe` choices into equality-wire states
would give exactly the abstract smoothing sum. This theorem checks the
finite index network itself for every public plane map. -/
theorem pottsMedialIndexNetworkValue_eq_smoothingSum
    (K : Type*) [CommRing K] (d u : ℕ)
    (input : PlanarPottsInput) :
    pottsMedialIndexNetworkValue K d u input =
      planarPottsMedialSmoothingSum K ((d : K) ^ u) input := by
  classical
  unfold pottsMedialIndexNetworkValue
    planarPottsMedialSmoothingSum
  apply Finset.sum_congr rfl
  intro selected _
  rw [pottsMedialStateWireValue_eq_loopPower, pow_add]

/-- The index network has the exact public Potts value after the
same source-paid normalization as the abstract smoothing sum. -/
theorem pottsMedialIndexNetworkValue_eq_pottsPoint
    (K : Type*) [CommRing K] (d u : ℕ)
    (input : PlanarPottsInput) :
    ((d : K) ^ u) ^ input.val.vertexCount *
      pottsMedialIndexNetworkValue K d u input =
        ((d : K) ^ u) ^ input.val.edgeCount *
          planarPottsQPointValue K (d ^ (2 * u)) 1 input := by
  rw [pottsMedialIndexNetworkValue_eq_smoothingSum]
  exact planarPottsMedialSmoothingSum_cable K d u input

end Undec.Core.Holant.Problem
