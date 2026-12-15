module

public import Undec.Core.Holant.Problem.PlanarPottsSubsetComponents

/-!
# Fixed-field planar Potts point values

The finite Fortuin–Kasteleyn identity is valid over any commutative
ring after the integer coefficients are mapped into that ring. This
is the exact value interface for a fixed algebraic point in E5. It
does not assert hardness at that point or an algorithm for encoding
its coordinates.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Polynomial

/-- Exact `q`-state Potts value at edge weight `v` in an arbitrary
commutative coefficient ring. -/
noncomputable def planarPottsQPointValue
    (K : Type*) [CommRing K]
    (q : ℕ) (v : K) (input : PlanarPottsInput) : K :=
  (planarPottsQPolynomial q input).eval₂ (Int.castRingHom K) v

/-- Every selected edge set contributes `q` per component and `v`
per selected edge. This is an exact polynomial identity at the fixed
coefficient-ring point, including zero and exceptional values. -/
theorem planarPottsQPointValue_eq_componentSum
    (K : Type*) [CommRing K]
    (q : ℕ) (v : K) (input : PlanarPottsInput) :
    planarPottsQPointValue K q v input =
      ∑ selected ∈
          (planarPottsEdgeRepresentatives input.val).powerset,
        (q : K) ^ planarPottsSubsetComponentCount input selected *
          v ^ selected.card := by
  classical
  unfold planarPottsQPointValue
  rw [planarPottsQPolynomial_eq_componentSum,
    Polynomial.eval₂_finsetSum]
  apply Finset.sum_congr rfl
  intro selected _
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_pow, Polynomial.eval₂_X]
  simp

/-- The antiferromagnetic zero-temperature point is the exact
`q`-colouring count in every coefficient ring. -/
theorem planarPottsQPointValue_neg_one
    (K : Type*) [CommRing K]
    (q : ℕ) (input : PlanarPottsInput) :
    planarPottsQPointValue K q (-1) input =
      (planarQColouringCount q input : K) := by
  unfold planarPottsQPointValue
  have hneg : (Int.castRingHom K) (-1 : ℤ) = (-1 : K) := by
    simp
  rw [← hneg]
  rw [Polynomial.eval₂_at_apply]
  rw [planarPottsQPolynomial_eval_neg_one]
  simp

end Undec.Core.Holant.Problem
