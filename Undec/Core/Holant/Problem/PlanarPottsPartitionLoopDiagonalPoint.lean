module

public import Undec.Core.Holant.Problem.PlanarPottsFixedFieldPoint
public import Undec.Core.Holant.Problem.PlanarPottsDiagonalRankPolynomial
public import Undec.Core.Holant.Problem.PlanarPottsSubsetGraphicRank
public import Mathlib.Tactic

/-!
# The partition-loop diagonal point as a fixed Potts value

At loop parameter `n`, the diagonal rank sum is the Tutte value at
`(1+n, 1+n)`, multiplied by `n` raised to the number of full-graph
components. The `n²`-state Potts model at edge weight `n` is this
coefficient multiplied by `n` once per source vertex. The proof is a
termwise identity on the public paired-dart edge occurrences, so it
also covers loops and parallel edges.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Polynomial
open scoped Classical

private theorem pottsDiagonalTerm
    {K : Type*} [CommSemiring K]
    (n : K) (V R r m : ℕ)
    (hrV : r ≤ V) (hRV : R ≤ V)
    (hdiag : 2 * r ≤ R + m) :
    (n ^ 2) ^ (V - r) * n ^ m =
      n ^ V * (n ^ (V - R) * n ^ (R + m - 2 * r)) := by
  calc
    (n ^ 2) ^ (V - r) * n ^ m = n ^ (2 * (V - r) + m) := by
      rw [pow_add, pow_mul]
    _ = n ^ (V + ((V - R) + (R + m - 2 * r))) := by
      congr 1
      omega
    _ = n ^ V * (n ^ (V - R) * n ^ (R + m - 2 * r)) := by
      rw [pow_add, pow_add]

private theorem diagonalEval
    (K : Type*) [CommRing K]
    (input : PlanarPottsInput) (n : ℕ) :
    ((planarPottsDiagonalRankPolynomial input).map
      (Int.castRingHom K)).eval (1 + (n : K)) =
      ∑ selected ∈ (planarPottsEdgeRepresentatives input.val).powerset,
        (n : K) ^
          ((input.val.vertexCount - planarPottsSubsetComponentCount input
             (planarPottsEdgeRepresentatives input.val)) +
           selected.card -
           2 * (input.val.vertexCount -
             planarPottsSubsetComponentCount input selected)) := by
  unfold planarPottsDiagonalRankPolynomial
  rw [Polynomial.map_sum, Polynomial.eval_finsetSum]
  simp [planarPottsCanonicalVertexCount_eq_vertexCount]

/-- The fixed `n²`-state Potts point at edge weight `n` equals the
partition-loop diagonal coefficient times `n` per source vertex. -/
theorem planarPottsSquareWeightPoint_eq_partitionLoopDiagonal
    (K : Type*) [CommRing K]
    (input : PlanarPottsInput) (n : ℕ) :
    planarPottsQPointValue K (n ^ 2) (n : K) input =
      (n : K) ^ input.val.vertexCount *
      ((n : K) ^
          (input.val.vertexCount -
            (input.val.vertexCount -
              planarPottsSubsetComponentCount input
                (planarPottsEdgeRepresentatives input.val))) *
        ((planarPottsDiagonalRankPolynomial input).map
          (Int.castRingHom K)).eval (1 + (n : K))) := by
  let reps := planarPottsEdgeRepresentatives input.val
  let V := input.val.vertexCount
  let R := V - planarPottsSubsetComponentCount input reps
  have hR : R ≤ V := Nat.sub_le _ _
  rw [planarPottsQPointValue_eq_componentSum, diagonalEval K]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro selected hselected
  have hsub : selected ⊆ reps := Finset.mem_powerset.mp hselected
  let r := V - planarPottsSubsetComponentCount input selected
  have hrV : r ≤ V := Nat.sub_le _ _
  have hrR : r ≤ R := by
    have hcomp := planarPottsSubsetComponentCount_antitone input hsub
    dsimp [R, r, V]
    omega
  have hrm : r ≤ selected.card :=
    planarPottsSubsetGraphicRank_le_card input selected
  have hdiag : 2 * r ≤ R + selected.card := by omega
  have hterm := pottsDiagonalTerm (n : K) V R r selected.card
    hrV hR hdiag
  have hcast : ((n ^ 2 : ℕ) : K) = (n : K) ^ 2 := by norm_cast
  have hVr : V - r = planarPottsSubsetComponentCount input selected := by
    have hcomp := planarPottsSubsetComponentCount_le_vertexCount input selected
    dsimp [V, r]
    omega
  conv_lhs => rw [hcast, ← hVr]
  simpa only [R, r, V] using hterm

end Undec.Core.Holant.Problem
