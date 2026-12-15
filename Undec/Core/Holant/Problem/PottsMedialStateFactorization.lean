module

public import Undec.Core.Holant.Problem.PottsMedialTensorExpansion
public import Undec.Core.Holant.Source.FinitePairing
public import Mathlib.Tactic

/-!
# Paired-dart factorization of a medial smoothing state

The source edge pairing divides the dart product into one two-factor
contribution per undirected edge. This is the combinatorial step in
identifying a selected tensor expansion term with the loop network.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.FinitePairing
open Undec.Core.Holant.Source.Permutation
open scoped Classical BigOperators

/-- Any finite dart product factors over the two endpoints of each
source edge. -/
theorem pottsMedialDartProduct_eq_edgeProduct
    {K : Type*} [CommMonoid K]
    (code : MapCode) (hwell : code.WellFormed)
    (f : Fin code.dartCount → K) :
    (∏ dart : Fin code.dartCount, f dart) =
      ∏ representative ∈ planarPottsEdgeRepresentatives code,
        f representative * f (code.pairing representative) := by
  classical
  let lower := LowerEndpoint code.pairing
  letI : Finite lower :=
    Finite.of_injective Subtype.val Subtype.val_injective
  letI : Fintype lower := Fintype.ofFinite _
  let e : lower × Bool ≃ Fin code.dartCount :=
    (Equiv.prodComm lower Bool).trans
      (boolProdLowerEndpointEquiv code.pairing
        hwell.2.1 hwell.2.2)
  have hreindex :
      (∏ dart : Fin code.dartCount, f dart) =
        ∏ rb : lower × Bool, f (e rb) := by
    exact (Fintype.prod_equiv e (fun rb => f (e rb)) f
      (fun _ => rfl)).symm
  rw [hreindex, Fintype.prod_prod_type]
  have hsubtype :
      (∏ representative ∈ planarPottsEdgeRepresentatives code,
        f representative * f (code.pairing representative)) =
      ∏ representative : lower,
        f representative.val * f (code.pairing representative.val) := by
    apply Finset.prod_subtype
    intro representative
    simp [planarPottsEdgeRepresentatives]
  rw [hsubtype]
  apply Finset.prod_congr rfl
  intro representative _
  simp [e, boolProdLowerEndpointEquiv,
    mul_comm]

/-- A selected subset of smaller-dart representatives cannot contain
the paired larger dart. -/
private theorem mate_not_selected
    (code : MapCode) (hwell : code.WellFormed)
    (selected : Finset (Fin code.dartCount))
    (hselected : selected ⊆ planarPottsEdgeRepresentatives code)
    (representative : Fin code.dartCount)
    (hrepresentative :
      representative ∈ planarPottsEdgeRepresentatives code) :
    code.pairing representative ∉ selected := by
  intro hmate
  have hfirst : representative < code.pairing representative :=
    (Finset.mem_filter.mp hrepresentative).2
  have hsecond : code.pairing representative < representative := by
    simpa only [hwell.2.1 representative] using
      (Finset.mem_filter.mp (hselected hmate)).2
  exact (lt_asymm hfirst hsecond)

/-- For a representative dart, membership in the selected two-dart
support is equivalent to selection of its source edge. -/
private theorem representative_mem_selectedDarts_iff
    (code : MapCode) (hwell : code.WellFormed)
    (selected : Finset (Fin code.dartCount))
    (hselected : selected ⊆ planarPottsEdgeRepresentatives code)
    (representative : Fin code.dartCount)
    (hrepresentative :
      representative ∈ planarPottsEdgeRepresentatives code) :
    representative ∈ planarPottsSelectedDarts code selected ↔
      representative ∈ selected := by
  rw [mem_planarPottsSelectedDarts_iff code hwell]
  simp [mate_not_selected code hwell selected hselected
    representative hrepresentative]

/-- The mate of a representative is selected exactly when that source
edge is selected. -/
private theorem mate_mem_selectedDarts_iff
    (code : MapCode) (hwell : code.WellFormed)
    (selected : Finset (Fin code.dartCount))
    (hselected : selected ⊆ planarPottsEdgeRepresentatives code)
    (representative : Fin code.dartCount)
    (hrepresentative :
      representative ∈ planarPottsEdgeRepresentatives code) :
    code.pairing representative ∈
        planarPottsSelectedDarts code selected ↔
      representative ∈ selected := by
  rw [mem_planarPottsSelectedDarts_iff code hwell]
  rw [hwell.2.1 representative]
  simp [mate_not_selected code hwell selected hselected
    representative hrepresentative]

/-- The equality-wire factor of one dart in a selected state. -/
private noncomputable def wireFactor
    {K : Type} [CommSemiring K] {d u : ℕ}
    (input : PlanarPottsInput)
    (selected : Finset (Fin input.val.dartCount))
    (label : Fin input.val.dartCount → (Fin u → Fin d))
    (dart : Fin input.val.dartCount) : K :=
  if label
      ((input.val.rotationPermutation input.property.1 *
        planarPottsPartialPairing input.val input.property.1
          selected) dart) = label dart then 1 else 0

/-- At one paired edge, the selected partial permutation gives exactly
the crossing factor if selected and the return factor otherwise. -/
private theorem wireFactor_pair
    {K : Type} [CommSemiring K] {d u : ℕ}
    (input : PlanarPottsInput)
    (selected : Finset (Fin input.val.dartCount))
    (hselected : selected ⊆
      planarPottsEdgeRepresentatives input.val)
    (label : Fin input.val.dartCount → (Fin u → Fin d))
    (representative : Fin input.val.dartCount)
    (hrepresentative : representative ∈
      planarPottsEdgeRepresentatives input.val) :
    wireFactor (K := K) input selected label representative *
        wireFactor (K := K) input selected label
          (input.val.pairing representative) =
      if representative ∈ selected then
        pottsMedialCrossingFactor (K := K) input label representative
      else pottsMedialReturnFactor (K := K) input label representative := by
  classical
  have hfirst := representative_mem_selectedDarts_iff
    input.val input.property.1 selected hselected
    representative hrepresentative
  have hsecond := mate_mem_selectedDarts_iff
    input.val input.property.1 selected hselected
    representative hrepresentative
  have hpartialFirst :
      planarPottsPartialPairing input.val input.property.1
          selected representative =
        if representative ∈
            planarPottsSelectedDarts input.val selected
        then input.val.pairing representative
        else representative := rfl
  have hpartialSecond :
      planarPottsPartialPairing input.val input.property.1
          selected (input.val.pairing representative) =
        if input.val.pairing representative ∈
            planarPottsSelectedDarts input.val selected
        then input.val.pairing (input.val.pairing representative)
        else input.val.pairing representative := rfl
  by_cases hrep : representative ∈ selected
  · simp [wireFactor, Equiv.Perm.mul_apply,
      hpartialFirst, hpartialSecond,
      hfirst.mpr hrep, hsecond.mpr hrep,
      input.property.1.2.1 representative,
      pottsMedialCrossingFactor, hrep]
    split_ifs <;> simp_all [eq_comm]
  · have hfirst' := hfirst.not.mpr hrep
    have hsecond' := hsecond.not.mpr hrep
    simp [wireFactor, Equiv.Perm.mul_apply,
      hpartialFirst, hpartialSecond,
      hfirst', hsecond', pottsMedialReturnFactor, hrep,
      eq_comm]

/-- The entire selected state's dart product is the product of its
local crossing and return terms. -/
private theorem wireFactor_dartProduct
    {K : Type} [CommSemiring K] {d u : ℕ}
    (input : PlanarPottsInput)
    (selected : Finset (Fin input.val.dartCount))
    (hselected : selected ⊆
      planarPottsEdgeRepresentatives input.val)
    (label : Fin input.val.dartCount → (Fin u → Fin d)) :
    (∏ dart : Fin input.val.dartCount,
      wireFactor (K := K) input selected label dart) =
      ∏ representative ∈ planarPottsEdgeRepresentatives input.val,
        if representative ∈ selected then
          pottsMedialCrossingFactor input label representative
        else pottsMedialReturnFactor input label representative := by
  rw [pottsMedialDartProduct_eq_edgeProduct
    input.val input.property.1]
  apply Finset.prod_congr rfl
  intro representative hrepresentative
  exact wireFactor_pair input selected hselected
    label representative hrepresentative

private theorem edgeProduct_ite_of_subset
    {α K : Type*} [DecidableEq α] [CommMonoid K]
    (edges selected : Finset α) (hselected : selected ⊆ edges)
    (crossing returning : α → K) :
    (∏ edge ∈ selected, crossing edge) *
        (∏ edge ∈ edges \ selected, returning edge) =
      ∏ edge ∈ edges,
        if edge ∈ selected then crossing edge else returning edge := by
  classical
  have hpos : edges.filter (· ∈ selected) = selected := by
    ext edge
    simp only [Finset.mem_filter]
    exact and_iff_right_of_imp (fun h => hselected h)
  have hneg : edges.filter (· ∉ selected) = edges \ selected := by
    ext edge
    simp only [Finset.mem_filter, Finset.mem_sdiff]
  rw [Finset.prod_ite, hpos, hneg]

private theorem edgeProduct_scalar_of_subset
    {α K : Type*} [DecidableEq α] [CommMonoid K]
    (edges selected : Finset α) (hselected : selected ⊆ edges)
    (δ : K) :
    (∏ edge ∈ edges, if edge ∈ selected then (1 : K) else δ) =
      δ ^ (edges.card - selected.card) := by
  classical
  have hpos : edges.filter (· ∈ selected) = selected := by
    ext edge
    simp only [Finset.mem_filter]
    exact and_iff_right_of_imp (fun h => hselected h)
  have hneg : edges.filter (· ∉ selected) = edges \ selected := by
    ext edge
    simp only [Finset.mem_filter, Finset.mem_sdiff]
  rw [Finset.prod_ite, hpos, hneg]
  simp [Finset.prod_const, Finset.card_sdiff_of_subset hselected]

/-- For one selected subset and one cable-label assignment, the
expanded tensor term is exactly its loop-network equality product,
with one scalar `δ` per unselected source edge. -/
private theorem pottsMedialSelectedTensorTerm_eq_wireProduct
    {K : Type} [Field K] (d u : ℕ)
    (input : PlanarPottsInput)
    (selected : Finset (Fin input.val.dartCount))
    (hselected : selected ⊆
      planarPottsEdgeRepresentatives input.val)
    (label : Fin input.val.dartCount → (Fin u → Fin d)) :
    (∏ representative ∈ selected,
      pottsMedialCrossingFactor input label representative) *
      (∏ representative ∈
          planarPottsEdgeRepresentatives input.val \ selected,
        (d : K) ^ u *
          pottsMedialReturnFactor input label representative) =
      ((d : K) ^ u) ^ (input.val.edgeCount - selected.card) *
        (∏ dart : Fin input.val.dartCount,
          wireFactor input selected label dart) := by
  classical
  let edges := planarPottsEdgeRepresentatives input.val
  let δ : K := (d : K) ^ u
  have hite :
      (∏ representative ∈ selected,
        pottsMedialCrossingFactor input label representative) *
        (∏ representative ∈ edges \ selected,
          δ * pottsMedialReturnFactor input label representative) =
        ∏ representative ∈ edges,
          if representative ∈ selected then
            pottsMedialCrossingFactor input label representative
          else δ * pottsMedialReturnFactor input label representative :=
    edgeProduct_ite_of_subset edges selected hselected _ _
  rw [hite]
  have hsplit :
      (∏ representative ∈ edges,
        if representative ∈ selected then
          pottsMedialCrossingFactor input label representative
        else δ * pottsMedialReturnFactor input label representative) =
      (∏ representative ∈ edges,
        if representative ∈ selected then (1 : K) else δ) *
      (∏ representative ∈ edges,
        if representative ∈ selected then
          pottsMedialCrossingFactor input label representative
        else pottsMedialReturnFactor input label representative) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro representative _
    split_ifs <;> simp
  rw [hsplit, edgeProduct_scalar_of_subset edges selected hselected δ]
  have hcard := planarPottsEdgeRepresentatives_card_eq_edgeCount
    input.val input.property.1
  rw [hcard]
  exact congrArg
    (fun x : K => δ ^ (input.val.edgeCount - selected.card) * x)
    (wireFactor_dartProduct input selected hselected label).symm

/-- For every public plane map, the product of local `I + δe` site
matrices has exactly the selected-loop index-network value. -/
theorem pottsMedialSiteContraction_eq_indexNetworkValue
    (K : Type) [Field K] (d u : ℕ)
    (input : PlanarPottsInput) :
    pottsMedialSiteContraction K d u input =
      pottsMedialIndexNetworkValue K d u input := by
  classical
  rw [pottsMedialSiteContraction_eq_subsetSum]
  unfold pottsMedialIndexNetworkValue
  apply Finset.sum_congr rfl
  intro selected hselected
  have hsubset : selected ⊆
      planarPottsEdgeRepresentatives input.val :=
    Finset.mem_powerset.mp hselected
  change
    (∑ label : Fin input.val.dartCount → (Fin u → Fin d),
      (∏ representative ∈ selected,
        pottsMedialCrossingFactor input label representative) *
      (∏ representative ∈
          planarPottsEdgeRepresentatives input.val \ selected,
        (d : K) ^ u *
          pottsMedialReturnFactor input label representative)) =
      ((d : K) ^ u) ^ (input.val.edgeCount - selected.card) *
        ∑ label : Fin input.val.dartCount → (Fin u → Fin d),
          ∏ dart : Fin input.val.dartCount,
            wireFactor input selected label dart
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro label _
  exact pottsMedialSelectedTensorTerm_eq_wireProduct
    d u input selected hsubset label

/-- The variable-map local matrix contraction has the exact Potts
value after the same source-paid normalization as the smoothing sum. -/
theorem pottsMedialSiteContraction_eq_pottsPoint
    (K : Type) [Field K] (d u : ℕ)
    (input : PlanarPottsInput) :
    ((d : K) ^ u) ^ input.val.vertexCount *
      pottsMedialSiteContraction K d u input =
        ((d : K) ^ u) ^ input.val.edgeCount *
          planarPottsQPointValue K (d ^ (2 * u)) 1 input := by
  rw [pottsMedialSiteContraction_eq_indexNetworkValue]
  exact pottsMedialIndexNetworkValue_eq_pottsPoint K d u input

end Undec.Core.Holant.Problem
