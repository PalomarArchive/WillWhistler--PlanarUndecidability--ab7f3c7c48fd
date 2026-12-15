module

public import Undec.Core.Holant.Problem.PottsMedialStateFactorization

/-! The weighted crossing and return smoothings on a planar medial map. -/

@[expose] public section

namespace Undec.Medial

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation
open Undec.Core.Holant.TwoUnitPlane
open scoped Classical BigOperators

/-- The product of the actual local matrices with crossing weight `x` and return weight `y`. -/
noncomputable def weightedSiteContraction (K : Type) [Field K] (d u : ℕ)
    (x y : K) (input : PlanarPottsInput) : K :=
  ∑ label : Fin input.val.dartCount → (Fin u → Fin d),
    ∏ r ∈ planarPottsEdgeRepresentatives input.val,
      matrixValue (x, y) (pottsMedialEdgeRow input label r) (pottsMedialEdgeColumn input label r)

/-- One contribution of a selected subset, including both smoothing weights and all loops. -/
noncomputable def weightedSmoothingSum (K : Type) [Field K] (d u : ℕ)
    (x y : K) (input : PlanarPottsInput) : K :=
  ∑ selected ∈ (planarPottsEdgeRepresentatives input.val).powerset,
    (x ^ selected.card * y ^ (input.val.edgeCount - selected.card)) *
      pottsMedialStateWireValue K d u input selected

private theorem weightedEdgeMatrix {K : Type} [Field K] {d u : ℕ}
    (x y : K) (input : PlanarPottsInput) (label : Fin input.val.dartCount → (Fin u → Fin d))
    (r : Fin input.val.dartCount) :
    matrixValue (x, y) (pottsMedialEdgeRow input label r) (pottsMedialEdgeColumn input label r) =
      x * pottsMedialCrossingFactor input label r + y * pottsMedialReturnFactor input label r := by
  simp [matrixValue, cupCapMatrix, equalityCupVector, Matrix.one_apply, Prod.mk.injEq,
    smul_eq_mul, pottsMedialEdgeRow, pottsMedialEdgeColumn, pottsMedialCrossingFactor,
    pottsMedialReturnFactor]

private noncomputable def wireFactor {K : Type} [CommSemiring K] {d u : ℕ}
    (input : PlanarPottsInput) (selected : Finset (Fin input.val.dartCount))
    (label : Fin input.val.dartCount → (Fin u → Fin d)) (dart : Fin input.val.dartCount) : K :=
  if label ((input.val.rotationPermutation input.property.1 *
      planarPottsPartialPairing input.val input.property.1 selected) dart) = label dart
    then 1 else 0

private theorem wireFactor_pair {K : Type} [CommSemiring K] {d u : ℕ}
    (input : PlanarPottsInput) (selected : Finset (Fin input.val.dartCount))
    (hselected : selected ⊆ planarPottsEdgeRepresentatives input.val)
    (label : Fin input.val.dartCount → (Fin u → Fin d)) (r : Fin input.val.dartCount)
    (hr : r ∈ planarPottsEdgeRepresentatives input.val) :
    wireFactor (K := K) input selected label r *
        wireFactor (K := K) input selected label (input.val.pairing r) =
      if r ∈ selected then pottsMedialCrossingFactor input label r
      else pottsMedialReturnFactor input label r := by
  classical
  let code := input.val
  have hmate : code.pairing r ∉ selected := by
    intro hm
    have hlt := (Finset.mem_filter.mp hr).2
    have hgt := (Finset.mem_filter.mp (hselected hm)).2
    rw [input.property.1.2.1 r] at hgt
    exact lt_asymm hlt hgt
  have hself : r ∈ planarPottsSelectedDarts code selected ↔ r ∈ selected := by
    rw [mem_planarPottsSelectedDarts_iff code input.property.1]
    simp [hmate]
  have hother : code.pairing r ∈ planarPottsSelectedDarts code selected ↔ r ∈ selected := by
    rw [mem_planarPottsSelectedDarts_iff code input.property.1, input.property.1.2.1 r]
    simp [hmate]
  change (if label (code.rotation (planarPottsPartialPairing code input.property.1 selected r)) =
      label r then 1 else 0) *
    (if label (code.rotation (planarPottsPartialPairing code input.property.1 selected
        (code.pairing r))) = label (code.pairing r) then 1 else 0) = _
  have hpartial (a : Fin code.dartCount) :
      planarPottsPartialPairing code input.property.1 selected a =
        if a ∈ planarPottsSelectedDarts code selected then code.pairing a else a := rfl
  simp only [hpartial r, hpartial (code.pairing r), hself, hother]
  by_cases hs : r ∈ selected
  · simp [hs, pottsMedialCrossingFactor, code, input.property.1.2.1 r]
    split_ifs <;> simp_all [eq_comm]
  · simp [hs, pottsMedialReturnFactor, code, eq_comm]

private theorem wireProduct_eq_smoothingProduct {K : Type} [CommSemiring K] {d u : ℕ}
    (input : PlanarPottsInput) (selected : Finset (Fin input.val.dartCount))
    (hselected : selected ⊆ planarPottsEdgeRepresentatives input.val)
    (label : Fin input.val.dartCount → (Fin u → Fin d)) :
    (∏ dart : Fin input.val.dartCount, wireFactor (K := K) input selected label dart) =
      (∏ r ∈ selected, pottsMedialCrossingFactor input label r) *
      (∏ r ∈ planarPottsEdgeRepresentatives input.val \ selected,
        pottsMedialReturnFactor input label r) := by
  classical
  let edges := planarPottsEdgeRepresentatives input.val
  calc
    _ = ∏ r ∈ edges,
          if r ∈ selected then pottsMedialCrossingFactor input label r
          else pottsMedialReturnFactor input label r := by
        rw [pottsMedialDartProduct_eq_edgeProduct input.val input.property.1]
        exact Finset.prod_congr rfl fun r hr => wireFactor_pair input selected hselected label r hr
    _ = _ := by
        have hcross : edges.filter (· ∈ selected) = selected := by
          ext r
          exact Finset.mem_filter.trans (and_iff_right_of_imp (fun h => hselected h))
        have hreturn : edges.filter (· ∉ selected) = edges \ selected := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_sdiff]
        rw [Finset.prod_ite, hcross, hreturn]

/-- The actual weighted local contraction is the weighted loop sum. -/
theorem weightedSiteContraction_eq_smoothingSum (K : Type) [Field K] (d u : ℕ)
    (x y : K) (input : PlanarPottsInput) :
    weightedSiteContraction K d u x y input = weightedSmoothingSum K d u x y input := by
  classical
  unfold weightedSiteContraction weightedSmoothingSum
  simp_rw [weightedEdgeMatrix, Finset.prod_add]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro selected hmem
  have hs := Finset.mem_powerset.mp hmem
  rw [pottsMedialStateWireValue, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro label _
  change _ = (x ^ selected.card * y ^ (input.val.edgeCount - selected.card)) *
    (∏ dart : Fin input.val.dartCount, wireFactor (K := K) input selected label dart)
  simp only [Finset.prod_mul_distrib, Finset.prod_const]
  rw [Finset.card_sdiff_of_subset hs, planarPottsEdgeRepresentatives_card_eq_edgeCount _ input.property.1,
    wireProduct_eq_smoothingProduct input selected hs label]
  ring

/-- The polynomial subset sum after multiplication by one loop factor per source vertex. -/
noncomputable def weightedSubsetValue (K : Type) [Field K] (d u : ℕ)
    (x y : K) (input : PlanarPottsInput) : K :=
  ∑ selected ∈ (planarPottsEdgeRepresentatives input.val).powerset,
    (x ^ selected.card * y ^ (input.val.edgeCount - selected.card)) *
      ((d : K) ^ u) ^ (2 * planarPottsSubsetComponentCount input selected + selected.card)

/-- Cross multiplication uses the planar boundary Euler relation in each state. The weights
can vanish because every term is a polynomial in them. -/
theorem weightedSiteContraction_eq_subsetValue (K : Type) [Field K] (d u : ℕ)
    (x y : K) (input : PlanarPottsInput) :
    ((d : K) ^ u) ^ input.val.vertexCount * weightedSiteContraction K d u x y input =
      weightedSubsetValue K d u x y input := by
  classical
  rw [weightedSiteContraction_eq_smoothingSum, weightedSmoothingSum, weightedSubsetValue,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro selected hmem
  have hboundary := planarPottsPartialBoundaryOrbitCount input selected (Finset.mem_powerset.mp hmem)
  have hexponent : input.val.vertexCount + orbitCount
      (input.val.rotationPermutation input.property.1 *
        planarPottsPartialPairing input.val input.property.1 selected) =
      2 * planarPottsSubsetComponentCount input selected + selected.card := by
    omega
  rw [pottsMedialStateWireValue_eq_loopPower, ← hexponent, pow_add]
  ring

/-- Dividing by the nonzero return weight identifies the subset sum with the
Fortuin–Kasteleyn point at `q = d^(2u)` and `v = x·d^u/y`. -/
theorem weightedSubsetValue_eq_pottsPoint (K : Type) [Field K] (d u : ℕ)
    (x y : K) (hy : y ≠ 0) (input : PlanarPottsInput) :
    weightedSubsetValue K d u x y input =
      y ^ input.val.edgeCount * planarPottsQPointValue K (d ^ (2 * u)) (x * (d : K) ^ u / y) input := by
  classical
  rw [weightedSubsetValue, planarPottsQPointValue_eq_componentSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro selected hmem
  have hcard : selected.card ≤ input.val.edgeCount :=
    (Finset.card_le_card (Finset.mem_powerset.mp hmem)).trans
      (planarPottsEdgeRepresentatives_card_eq_edgeCount input.val input.property.1).le
  let δ := (d : K) ^ u
  have hq : ((d ^ (2 * u) : ℕ) : K) = δ ^ 2 := by
    rw [Nat.cast_pow, show 2 * u = u * 2 by omega, pow_mul]
  have hsel : y ^ selected.card * (x * δ / y) ^ selected.card = x ^ selected.card * δ ^ selected.card := by
    rw [div_pow, ← mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero _ hy), mul_pow]
  have hyPower : y ^ input.val.edgeCount = y ^ (input.val.edgeCount - selected.card) * y ^ selected.card := by
    rw [← pow_add, Nat.sub_add_cancel hcard]
  rw [hq, hyPower, pow_add, pow_mul]
  change _ = y ^ (input.val.edgeCount - selected.card) * y ^ selected.card *
    ((δ ^ 2) ^ planarPottsSubsetComponentCount input selected * (x * δ / y) ^ selected.card)
  rw [show y ^ (input.val.edgeCount - selected.card) * y ^ selected.card *
    ((δ ^ 2) ^ planarPottsSubsetComponentCount input selected * (x * δ / y) ^ selected.card) =
      y ^ (input.val.edgeCount - selected.card) * (δ ^ 2) ^ planarPottsSubsetComponentCount input selected *
        (y ^ selected.card * (x * δ / y) ^ selected.card) by ac_rfl, hsel]
  change (x ^ selected.card * y ^ (input.val.edgeCount - selected.card)) *
    ((δ ^ 2) ^ planarPottsSubsetComponentCount input selected * δ ^ selected.card) = _
  ac_rfl

end Undec.Medial
