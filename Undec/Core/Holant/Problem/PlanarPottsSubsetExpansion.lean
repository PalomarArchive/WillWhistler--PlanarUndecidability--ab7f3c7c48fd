module

public import Undec.Core.Holant.Problem.PlanarPottsAnyColourPolynomial
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Edge-subset expansion of the planar Potts spin polynomial

The `q`-state spin sum expands into one term per subset of the public
map's undirected edges. The coefficient counts colourings constant
around vertices and on every selected edge. This is the finite
Fortuin–Kasteleyn expansion before replacing that coefficient by a
power of `q` indexed by the selected subgraph's components.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Polynomial

/-- The colourings constant along every selected edge and around
every original vertex. -/
def PottsSubsetCompatible (q : ℕ) (input : PlanarPottsInput)
    (selected : Finset (Fin input.val.dartCount))
    (colour : Fin input.val.dartCount → Fin q) : Prop :=
  (∀ dart, colour (input.val.rotation dart) = colour dart) ∧
    (∀ dart ∈ selected,
      colour (input.val.pairing dart) = colour dart)

instance (q : ℕ) (input : PlanarPottsInput)
    (selected : Finset (Fin input.val.dartCount))
    (colour : Fin input.val.dartCount → Fin q) :
    Decidable (PottsSubsetCompatible q input selected colour) := by
  unfold PottsSubsetCompatible
  infer_instance

/-- The edge-subset expression, with the compatibility count still
written as a finite spin sum. -/
noncomputable def planarPottsQSubsetPolynomial
    (q : ℕ) (input : PlanarPottsInput) : Polynomial ℤ :=
  ∑ selected ∈ (planarPottsEdgeRepresentatives input.val).powerset,
    ∑ colour : Fin input.val.dartCount → Fin q,
      if PottsSubsetCompatible q input selected colour
      then X ^ selected.card else 0

/-- The integer coefficient attached to one selected edge set. -/
def planarPottsQSubsetColouringCount
    (q : ℕ) (input : PlanarPottsInput)
    (selected : Finset (Fin input.val.dartCount)) : ℕ :=
  ∑ colour : Fin input.val.dartCount → Fin q,
    if PottsSubsetCompatible q input selected colour then 1 else 0

/-- Each subset contributes its compatible-colouring count times the
appropriate power of the edge weight. -/
theorem planarPottsQSubsetPolynomial_eq_coefficients
    (q : ℕ) (input : PlanarPottsInput) :
    planarPottsQSubsetPolynomial q input =
      ∑ selected ∈
          (planarPottsEdgeRepresentatives input.val).powerset,
        C (planarPottsQSubsetColouringCount q input selected : ℤ) *
          X ^ selected.card := by
  classical
  unfold planarPottsQSubsetPolynomial
  apply Finset.sum_congr rfl
  intro selected _
  calc
    (∑ colour : Fin input.val.dartCount → Fin q,
      if PottsSubsetCompatible q input selected colour
      then X ^ selected.card else 0) =
      (∑ colour : Fin input.val.dartCount → Fin q,
        if PottsSubsetCompatible q input selected colour
        then (1 : Polynomial ℤ) else 0) * X ^ selected.card := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro colour _
          split_ifs <;> simp
    _ = C (planarPottsQSubsetColouringCount q input selected : ℤ) *
          X ^ selected.card := by
          congr 1
          unfold planarPottsQSubsetColouringCount
          rw [Nat.cast_sum, map_sum]
          apply Finset.sum_congr rfl
          intro colour _
          split_ifs <;> simp

private theorem edgePolynomial_as_sum
    (q : ℕ) (code : MapCode)
    (colour : Fin code.dartCount → Fin q)
    (dart : Fin code.dartCount) :
    planarPottsQEdgePolynomial q code colour dart =
      (if colour (code.pairing dart) = colour dart
        then X else 0) + 1 := by
  by_cases h : colour (code.pairing dart) = colour dart
  · simp [planarPottsQEdgePolynomial, h, add_comm]
  · simp [planarPottsQEdgePolynomial, h]

private theorem product_edgeIndicators
    (q : ℕ) (code : MapCode)
    (colour : Fin code.dartCount → Fin q)
    (selected : Finset (Fin code.dartCount)) :
    (∏ dart ∈ selected,
      if colour (code.pairing dart) = colour dart
      then (X : Polynomial ℤ) else 0) =
      if ∀ dart ∈ selected,
          colour (code.pairing dart) = colour dart
      then X ^ selected.card else 0 := by
  classical
  by_cases h : ∀ dart ∈ selected,
      colour (code.pairing dart) = colour dart
  · rw [ite_eq_left h]
    have hterm : ∀ dart ∈ selected,
        (if colour (code.pairing dart) = colour dart
          then (X : Polynomial ℤ) else 0) = X := by
      intro dart hdart
      simp [h dart hdart]
    simp only [Finset.prod_congr rfl hterm]
    simp
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨dart, hdart, hbad⟩ := h
    exact Finset.prod_eq_zero hdart (by simp [hbad])

private theorem edgeProduct_subsetSum
    (q : ℕ) (input : PlanarPottsInput)
    (colour : Fin input.val.dartCount → Fin q) :
    (∏ dart ∈ planarPottsEdgeRepresentatives input.val,
      planarPottsQEdgePolynomial q input.val colour dart) =
      ∑ selected ∈
          (planarPottsEdgeRepresentatives input.val).powerset,
        if ∀ dart ∈ selected,
            colour (input.val.pairing dart) = colour dart
        then X ^ selected.card else 0 := by
  classical
  let edges := planarPottsEdgeRepresentatives input.val
  calc
    (∏ dart ∈ edges,
        planarPottsQEdgePolynomial q input.val colour dart) =
      ∏ dart ∈ edges,
        ((if colour (input.val.pairing dart) = colour dart
          then (X : Polynomial ℤ) else 0) + 1) := by
        apply Finset.prod_congr rfl
        intro dart _
        exact edgePolynomial_as_sum q input.val colour dart
    _ = ∑ selected ∈ edges.powerset,
          (∏ dart ∈ selected,
            if colour (input.val.pairing dart) = colour dart
            then (X : Polynomial ℤ) else 0) *
              ∏ _dart ∈ edges \ selected, (1 : Polynomial ℤ) := by
        exact Finset.prod_add _ _ _
    _ = ∑ selected ∈ edges.powerset,
          if ∀ dart ∈ selected,
              colour (input.val.pairing dart) = colour dart
          then X ^ selected.card else 0 := by
        apply Finset.sum_congr rfl
        intro selected _
        rw [product_edgeIndicators]
        simp

/-- The exact finite edge-subset expansion holds for every colour
count, including zero, and for loops and repeated map edges. -/
theorem planarPottsQPolynomial_eq_subsetPolynomial
    (q : ℕ) (input : PlanarPottsInput) :
    planarPottsQPolynomial q input =
      planarPottsQSubsetPolynomial q input := by
  classical
  unfold planarPottsQPolynomial planarPottsQSubsetPolynomial
  calc
    (∑ colour : Fin input.val.dartCount → Fin q,
      if ∀ dart, colour (input.val.rotation dart) = colour dart then
        ∏ dart ∈ planarPottsEdgeRepresentatives input.val,
          planarPottsQEdgePolynomial q input.val colour dart
      else 0) =
      ∑ colour : Fin input.val.dartCount → Fin q,
        ∑ selected ∈
          (planarPottsEdgeRepresentatives input.val).powerset,
          if PottsSubsetCompatible q input selected colour
          then X ^ selected.card else 0 := by
        apply Finset.sum_congr rfl
        intro colour _
        by_cases hrotation :
            ∀ dart, colour (input.val.rotation dart) = colour dart
        · rw [ite_eq_left hrotation, edgeProduct_subsetSum]
          apply Finset.sum_congr rfl
          intro selected _
          simp [PottsSubsetCompatible, hrotation]
        · rw [ite_eq_right hrotation]
          simp [PottsSubsetCompatible, hrotation]
    _ = ∑ selected ∈
          (planarPottsEdgeRepresentatives input.val).powerset,
          ∑ colour : Fin input.val.dartCount → Fin q,
            if PottsSubsetCompatible q input selected colour
            then X ^ selected.card else 0 := by
        rw [Finset.sum_comm]

end Undec.Core.Holant.Problem
