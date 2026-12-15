module

public import Undec.Network.IntegerFiveQueryValue
public import Undec.Medial.Tutte

/-! Tutte normalization of the signed Potts query at `(0, -2)`. -/

@[expose] public section

namespace Undec.IntegerFiveValues

open Core.Holant.Problem
open scoped BigOperators

/-- At the signed cubic point, the connected Potts value is the
Tutte evaluation times the source vertex normalization. -/
theorem signedPotts_eq_signedTutte (K : Type) [CommRing K] (input : PlanarPottsInput) :
    planarPottsQPointValue K 3 (-3) input =
      -(-3 : K) ^ input.val.vertexCount * Medial.tutteValue K input 0 (-2) := by
  classical
  rw [planarPottsQPointValue_eq_componentSum, Medial.tutteValue_subset, Finset.mul_sum,
    planarPottsFullEdge_componentCount_eq_one input]
  apply Finset.sum_congr rfl
  intro selected mem
  let components := planarPottsSubsetComponentCount input selected
  let vertices := input.val.vertexCount
  let edges := selected.card
  have positive : 1 ≤ components := by
    have h := planarPottsSubsetComponentCount_antitone input (Finset.mem_powerset.mp mem)
    rwa [planarPottsFullEdge_componentCount_eq_one input] at h
  have graphic := planarPottsSubsetGraphicRank_le_card input selected
  have bound : vertices ≤ components + edges := by
    unfold planarPottsSubsetGraphicRank at graphic
    change vertices - components ≤ edges at graphic
    omega
  have componentSum : 1 + (components - 1) = components := by omega
  have edgeSum : vertices + (components + edges - vertices) = components + edges := by omega
  change (3 : K) ^ components * (-3) ^ edges =
    -(-3 : K) ^ vertices * (((0 : K) - 1) ^ (components - 1) *
      ((-2 : K) - 1) ^ (components + edges - vertices))
  rw [zero_sub, show (-2 : K) - 1 = -3 by ring]
  symm
  calc
    _ = ((-1 : K) ^ 1 * (-1) ^ (components - 1)) *
        ((-3 : K) ^ vertices * (-3) ^ (components + edges - vertices)) := by ring
    _ = (-1 : K) ^ components * (-3) ^ (components + edges) := by
      rw [← pow_add, ← pow_add, componentSum, edgeSum]
    _ = _ := by
      rw [pow_add, ← mul_assoc, ← mul_pow]
      ring

/-- The value of the written query at the paper's signed Tutte point. -/
theorem cubicQueryCode_value_tutte {K : Type} [CommRing K] {p : Palette K 5}
    (mode : p.equalities = true) (right : p.right = [])
    (j : Fin p.left.length) (signature : p.left.get j = cubicTensor K) (input : PlanarPottsInput) :
    holant p (cubicQueryCode j.val input) =
      -(-3 : K) ^ (input.val.edgeCount + input.val.vertexCount) * Medial.tutteValue K input 0 (-2) := by
  rw [cubicQueryCode_value mode right j signature input, signedPotts_eq_signedTutte, pow_add]
  ring

end Undec.IntegerFiveValues
