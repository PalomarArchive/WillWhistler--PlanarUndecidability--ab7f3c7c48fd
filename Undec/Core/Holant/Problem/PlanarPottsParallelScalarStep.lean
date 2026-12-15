module

public import Undec.Core.Holant.Problem.PlanarPottsParallelEdgeWeights

/-!
# Scalar value of one public parallel-edge insertion

The public map code and the Potts spin sum are connected here without
using a graph isomorphism or a nonplanar shadow.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Statement
open Polynomial
open scoped Classical BigOperators

/-- Summing over two fresh finite values constrained to specified old
values contributes no multiplicity. -/
theorem sum_two_fixed
    {A B K : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    [CommRing K] (p : A → Prop) [DecidablePred p]
    (f : A → K) (a b : A → B) :
    (∑ data : A × B × B,
      if p data.1 ∧ data.2.1 = a data.1 ∧ data.2.2 = b data.1
        then f data.1 else 0) =
      ∑ x : A, if p x then f x else 0 := by
  classical
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hp : p x
  · simp only [hp, true_and, ite_true]
    calc
      (∑ x₁, ∑ x₂,
          if x₁ = a x ∧ x₂ = b x then f x else 0) =
          ∑ x₁, if x₁ = a x then f x else 0 := by
            apply Finset.sum_congr rfl
            intro x₁ _
            by_cases h : x₁ = a x
            · simp only [h, true_and, ite_true]
              exact Fintype.sum_ite_eq' (b x) (fun _ => f x)
            · simp [h]
      _ = f x := Fintype.sum_ite_eq' (a x) (fun _ => f x)
  · simp [hp]

/-- A fixed Potts point expanded over raw rotation-compatible dart
assignments. The edge representatives remain the public numeric ones. -/
theorem planarPottsQPointValue_eq_dartSpinSum
    (K : Type*) [CommRing K]
    (q : ℕ) (v : K) (input : PlanarPottsInput) :
    planarPottsQPointValue K q v input =
      ∑ colour : Fin input.val.dartCount → Fin q,
        if ∀ dart, colour (input.val.rotation dart) = colour dart then
          ∏ dart ∈ planarPottsEdgeRepresentatives input.val,
            pottsPointMatrix v (colour dart)
              (colour (input.val.pairing dart))
        else 0 := by
  classical
  unfold planarPottsQPointValue planarPottsQPolynomial
  rw [Polynomial.eval₂_finsetSum]
  apply Finset.sum_congr rfl
  intro colour _
  by_cases hrot : ∀ dart,
      colour (input.val.rotation dart) = colour dart
  · rw [ite_eq_left hrot, ite_eq_left hrot,
      Polynomial.eval₂_finsetProd]
    apply Finset.prod_congr rfl
    intro dart _
    by_cases heq : colour (input.val.pairing dart) = colour dart
    · have hsymm : colour dart = colour (input.val.pairing dart) := heq.symm
      simp only [planarPottsQEdgePolynomial, ite_eq_left heq,
        Polynomial.eval₂_add, Polynomial.eval₂_one,
        Polynomial.eval₂_X, pottsPointMatrix, ite_eq_left hsymm]
    · have hsymm : colour dart ≠ colour (input.val.pairing dart) :=
        Ne.symm heq
      simp only [planarPottsQEdgePolynomial, ite_eq_right heq,
        Polynomial.eval₂_one, pottsPointMatrix, ite_eq_right hsymm]
  · simp [hrot]

/-- One raw two-corner insertion adds exactly one Potts matrix factor
at the chosen old vertices, including equal-corner loops. -/
theorem planarPottsQPointValue_twoCornerEdge
    (K : Type*) [CommRing K] (q : ℕ) (v : K)
    (input output : PlanarPottsInput)
    (first second : Fin input.val.dartCount)
    (hcode : output.val =
      twoCornerEdgeMapCode input.val first second) :
    planarPottsQPointValue K q v output =
      ∑ colour : Fin input.val.dartCount → Fin q,
        if ∀ dart,
            colour (input.val.rotation dart) = colour dart then
          (∏ dart ∈ planarPottsEdgeRepresentatives input.val,
            pottsPointMatrix v (colour dart)
              (colour (input.val.pairing dart))) *
            pottsPointMatrix v (colour first) (colour second)
        else 0 := by
  rw [planarPottsQPointValue_eq_dartSpinSum]
  rw [hcode]
  classical
  let p : (Fin input.val.dartCount → Fin q) → Prop :=
    fun old => ∀ dart, old (input.val.rotation dart) = old dart
  let f : (Fin input.val.dartCount → Fin q) → K :=
    fun old =>
      (∏ dart ∈ planarPottsEdgeRepresentatives input.val,
        pottsPointMatrix v (old dart) (old (input.val.pairing dart))) *
          pottsPointMatrix v (old first) (old second)
  calc
    (∑ colour : Fin (twoCornerEdgeMapCode input.val first second).dartCount → Fin q,
      if ∀ dart, colour
          ((twoCornerEdgeMapCode input.val first second).rotation dart) =
            colour dart then
        ∏ dart ∈ planarPottsEdgeRepresentatives
            (twoCornerEdgeMapCode input.val first second),
          pottsPointMatrix v (colour dart)
            (colour ((twoCornerEdgeMapCode input.val first second).pairing dart))
      else 0) =
      ∑ data : (Fin input.val.dartCount → Fin q) × Fin q × Fin q,
        if p data.1 ∧ data.2.1 = data.1 first ∧
            data.2.2 = data.1 second
          then f data.1 else 0 := by
            apply Fintype.sum_equiv (parallelFunctionEquiv input.val q)
            intro colour
            have hcond :
                (∀ dart, colour
                  ((twoCornerEdgeMapCode input.val first second).rotation dart) =
                    colour dart) ↔
                p ((parallelFunctionEquiv input.val q) colour).1 ∧
                  ((parallelFunctionEquiv input.val q) colour).2.1 =
                    ((parallelFunctionEquiv input.val q) colour).1 first ∧
                  ((parallelFunctionEquiv input.val q) colour).2.2 =
                    ((parallelFunctionEquiv input.val q) colour).1 second := by
              simpa only [p, parallelFunctionEquiv, Equiv.coe_fn_mk,
                restrictParallelColour]
                using (parallelColour_compatible_iff input.val input.property.1
                  first second colour)
            by_cases hnew : ∀ dart, colour
                ((twoCornerEdgeMapCode input.val first second).rotation dart) =
                  colour dart
            · have hdata := hcond.mp hnew
              rw [ite_eq_left hnew, ite_eq_left hdata]
              let old := restrictParallelColour input.val colour
              have hcolour :
                  extendParallelColour input.val first second old =
                    colour := by
                funext dart
                rcases pendantDart_cases input.val dart with
                  ⟨prior, rfl⟩ | rfl | rfl
                · simp [old, restrictParallelColour]
                · simpa [old, restrictParallelColour, parallelFunctionEquiv]
                    using hdata.2.1.symm
                · simpa [old, restrictParallelColour, parallelFunctionEquiv]
                    using hdata.2.2.symm
              have hweight := parallelInsert_edgeWeightProduct K q v
                input.val first second old
              rw [hcolour] at hweight
              simpa only [f, parallelFunctionEquiv, Equiv.coe_fn_mk, old]
                using hweight
            · have hdata : ¬ (p ((parallelFunctionEquiv input.val q) colour).1 ∧
                  ((parallelFunctionEquiv input.val q) colour).2.1 =
                    ((parallelFunctionEquiv input.val q) colour).1 first ∧
                  ((parallelFunctionEquiv input.val q) colour).2.2 =
                    ((parallelFunctionEquiv input.val q) colour).1 second) :=
                fun h => hnew (hcond.mpr h)
              rw [ite_eq_right hnew, ite_eq_right hdata]
    _ = ∑ old : Fin input.val.dartCount → Fin q,
          if p old then f old else 0 :=
      sum_two_fixed p f (fun old => old first) (fun old => old second)
    _ = _ := rfl

end Undec.Core.Holant.Problem
