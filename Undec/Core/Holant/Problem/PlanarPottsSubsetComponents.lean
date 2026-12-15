module

public import Undec.Core.Holant.Problem.PlanarPottsSubsetExpansion
public import Mathlib.Logic.Relation

/-!
# Components of a selected Potts edge set

The selected edges and the original vertex rotations generate an
equivalence relation on darts. Compatible colourings are exactly
functions on its quotient, so their number is `q` to the number of
components. This is the combinatorial coefficient in the
Fortuin–Kasteleyn polynomial, with loops and parallel edges retained.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Polynomial

/-- One permitted dart step: a vertex rotation or a selected edge. -/
def pottsSubsetStep (input : PlanarPottsInput)
    (selected : Finset (Fin input.val.dartCount))
    (x y : Fin input.val.dartCount) : Prop :=
  y = input.val.rotation x ∨
    (x ∈ selected ∧ y = input.val.pairing x)

/-- Connectivity is the equivalence closure of the permitted steps. -/
def pottsSubsetSetoid (input : PlanarPottsInput)
    (selected : Finset (Fin input.val.dartCount)) :
    Setoid (Fin input.val.dartCount) :=
  Relation.EqvGen.setoid (pottsSubsetStep input selected)

theorem PottsSubsetCompatible.eq_of_eqvGen
    {q : ℕ} {input : PlanarPottsInput}
    {selected : Finset (Fin input.val.dartCount)}
    {colour : Fin input.val.dartCount → Fin q}
    (hcolour : PottsSubsetCompatible q input selected colour)
    {x y : Fin input.val.dartCount}
    (h : Relation.EqvGen (pottsSubsetStep input selected) x y) :
    colour x = colour y := by
  induction h with
  | rel x y hstep =>
      rcases hstep with hrotation | ⟨hselected, hpair⟩
      · subst y
        exact (hcolour.1 x).symm
      · subst y
        exact (hcolour.2 x hselected).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Compatible colourings of the selected subgraph are precisely
colourings of its component quotient. -/
noncomputable def pottsSubsetColouringEquiv
    (q : ℕ) (input : PlanarPottsInput)
    (selected : Finset (Fin input.val.dartCount)) :
    (Quotient (pottsSubsetSetoid input selected) → Fin q) ≃
      {colour : Fin input.val.dartCount → Fin q //
        PottsSubsetCompatible q input selected colour} := by
  classical
  refine {
    toFun := fun f => ⟨fun dart => f (Quotient.mk _ dart), ?_⟩
    invFun := fun colour => Quotient.lift colour.val ?_
    left_inv := ?_
    right_inv := ?_ }
  · constructor
    · intro dart
      have hrel : pottsSubsetSetoid input selected dart
          (input.val.rotation dart) :=
        Relation.EqvGen.rel _ _ (Or.inl rfl)
      exact (congrArg f (Quotient.sound hrel)).symm
    · intro dart hdart
      have hrel : pottsSubsetSetoid input selected dart
          (input.val.pairing dart) :=
        Relation.EqvGen.rel _ _ (Or.inr ⟨hdart, rfl⟩)
      exact (congrArg f (Quotient.sound hrel)).symm
  · intro x y h
    exact colour.property.eq_of_eqvGen h
  · intro f
    funext component
    induction component using Quotient.inductionOn with
    | _ dart => rfl
  · intro colour
    apply Subtype.ext
    funext dart
    rfl

/-- Number of selected-subgraph components, defined from the finite
dart quotient rather than an unproved graph-drawing correspondence. -/
noncomputable def planarPottsSubsetComponentCount
    (input : PlanarPottsInput)
    (selected : Finset (Fin input.val.dartCount)) : ℕ :=
  by
    classical
    exact Fintype.card (Quotient (pottsSubsetSetoid input selected))

/-- A fixed selected edge set has `q` independent colour choices per
component, including `q = 0` and isolated-vertex components. -/
theorem planarPottsQSubsetColouringCount_eq_pow_components
    (q : ℕ) (input : PlanarPottsInput)
    (selected : Finset (Fin input.val.dartCount)) :
    planarPottsQSubsetColouringCount q input selected =
      q ^ planarPottsSubsetComponentCount input selected := by
  classical
  have hcard :
      planarPottsQSubsetColouringCount q input selected =
        Fintype.card {colour : Fin input.val.dartCount → Fin q //
          PottsSubsetCompatible q input selected colour} := by
    simp [planarPottsQSubsetColouringCount, Fintype.card_subtype]
  have hequiv := Fintype.card_congr
    (pottsSubsetColouringEquiv q input selected)
  rw [hcard, ← hequiv]
  simp [planarPottsSubsetComponentCount]

/-- The finite Fortuin–Kasteleyn formula for the public plane map.
The component count is computed from the vertex rotations and the
selected edge steps; no graph-drawing theorem is assumed. -/
theorem planarPottsQPolynomial_eq_componentSum
    (q : ℕ) (input : PlanarPottsInput) :
    planarPottsQPolynomial q input =
      ∑ selected ∈
          (planarPottsEdgeRepresentatives input.val).powerset,
        C ((q ^ planarPottsSubsetComponentCount input selected : ℕ) : ℤ) *
          X ^ selected.card := by
  rw [planarPottsQPolynomial_eq_subsetPolynomial,
    planarPottsQSubsetPolynomial_eq_coefficients]
  apply Finset.sum_congr rfl
  intro selected _
  rw [planarPottsQSubsetColouringCount_eq_pow_components]

/-- The chromatic inclusion-exclusion formula on the same public
plane-map representation. -/
theorem planarQColouringCount_eq_componentAlternatingSum
    (q : ℕ) (input : PlanarPottsInput) :
    (planarQColouringCount q input : ℤ) =
      ∑ selected ∈
          (planarPottsEdgeRepresentatives input.val).powerset,
        ((q ^ planarPottsSubsetComponentCount input selected : ℕ) : ℤ) *
          (-1) ^ selected.card := by
  rw [← planarPottsQPolynomial_eval_neg_one,
    planarPottsQPolynomial_eq_componentSum, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro selected _
  simp

end Undec.Core.Holant.Problem
