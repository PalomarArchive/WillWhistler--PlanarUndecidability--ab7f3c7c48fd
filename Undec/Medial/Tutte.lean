module

public import Undec.Medial.LoopHardness

/-! The Tutte subset polynomial at the positive diagonal points used by the loop tensor. -/

@[expose] public section

namespace Undec.Medial

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Source (MapCode)
open Undec.Core.Holant.Statement
open scoped Classical BigOperators

/-- The two-variable Tutte polynomial on the public paired-dart edge occurrences. The
variables `false` and `true` are respectively the component and cycle-rank variables. -/
noncomputable def tuttePolynomial (input : PlanarPottsInput) : MvPolynomial Bool ℤ :=
  let edges := planarPottsEdgeRepresentatives input.val
  let components := planarPottsSubsetComponentCount input
  ∑ selected ∈ edges.powerset,
    (MvPolynomial.X false - 1) ^ (components selected - components edges) *
      (MvPolynomial.X true - 1) ^ (components selected + selected.card - input.val.vertexCount)

/-- Evaluate the Tutte polynomial over the selected exact coefficient ring. -/
noncomputable def tutteValue (K : Type) [CommRing K] (input : PlanarPottsInput)
    (x y : K) : K :=
  (tuttePolynomial input).eval₂ (Int.castRingHom K) (fun b => if b then y else x)

theorem tutteValue_subset (K : Type) [CommRing K] (input : PlanarPottsInput) (x y : K) :
    tutteValue K input x y = ∑ selected ∈ (planarPottsEdgeRepresentatives input.val).powerset,
      (x - 1) ^ (planarPottsSubsetComponentCount input selected -
        planarPottsSubsetComponentCount input (planarPottsEdgeRepresentatives input.val)) *
      (y - 1) ^ (planarPottsSubsetComponentCount input selected + selected.card -
        input.val.vertexCount) := by
  simp [tutteValue, tuttePolynomial, MvPolynomial.eval₂_sub]

private theorem tutteDiagonalTermExponent (input : PlanarPottsInput)
    (selected : Finset (Fin input.val.dartCount))
    (hs : selected ⊆ planarPottsEdgeRepresentatives input.val) :
    input.val.vertexCount + 1 +
      ((planarPottsSubsetComponentCount input selected - 1) +
        (planarPottsSubsetComponentCount input selected + selected.card - input.val.vertexCount)) =
      2 * planarPottsSubsetComponentCount input selected + selected.card := by
  have hcomponents := planarPottsSubsetComponentCount_antitone input hs
  rw [planarPottsFullEdge_componentCount_eq_one input] at hcomponents
  have hrank := planarPottsSubsetGraphicRank_le_card input selected
  unfold planarPottsSubsetGraphicRank at hrank
  omega

/-- For a connected plane graph, the square-domain Potts point is the diagonal Tutte value
times `q` and the source vertex factor. -/
theorem tutteDiagonal_eq_pottsPoint (K : Type) [CommRing K] (input : PlanarPottsInput) (q : ℕ) :
    (q : K) ^ input.val.vertexCount * ((q : K) * tutteValue K input (q + 1) (q + 1)) =
      planarPottsQPointValue K (q ^ 2) (q : K) input := by
  rw [tutteValue_subset, planarPottsQPointValue_eq_componentSum, ← mul_assoc, Finset.mul_sum,
    planarPottsFullEdge_componentCount_eq_one input]
  apply Finset.sum_congr rfl
  intro selected hsel
  have h := tutteDiagonalTermExponent input selected (Finset.mem_powerset.mp hsel)
  simp only [add_sub_cancel_right, Nat.cast_pow]
  rw [← pow_add, ← pow_succ, ← pow_add, h, pow_add, pow_mul]

/-- The written medial network has value `q` times the diagonal Tutte evaluation. -/
theorem loopQuery_eq_tutteDiagonal {q : ℕ} {P : Presentation q} {L : RowLabels P 1}
    (T : RowTables L 1 1) (hq : 0 < q) (input : PlanarPottsInput) :
    holant P.palette (weightedQuery T input).val =
      (q : P.K) * tutteValue P.K input (q + 1) (q + 1) := by
  let _ : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  apply mul_left_cancel₀ (pow_ne_zero input.val.vertexCount (Nat.cast_ne_zero.mpr hq.ne'))
  exact (loopQuery_value T input).trans (tutteDiagonal_eq_pottsPoint P.K input q).symm

/-- Each subset contributes a positive term at a positive integer diagonal point. -/
theorem tutteDiagonal_pos (input : PlanarPottsInput) {q : ℕ} (hq : 0 < q) :
    0 < tutteValue ℚ input (q + 1) (q + 1) := by
  rw [tutteValue_subset]
  simp only [add_sub_cancel_right]
  have hpositive : (0 : ℚ) < q := by exact_mod_cast hq
  apply Finset.sum_pos
  · intro selected _
    exact mul_pos (pow_pos hpositive _) (pow_pos hpositive _)
  · exact ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩

/-- Integer diagonal evaluations commute with the coefficient map from the rationals. -/
theorem tutteDiagonal_map {K : Type} [CommRing K] [Algebra ℚ K] (input : PlanarPottsInput)
    (q : ℕ) : algebraMap ℚ K (tutteValue ℚ input (q + 1) (q + 1)) =
      tutteValue K input (q + 1) (q + 1) := by
  simp [tutteValue_subset, map_sum]

/-- Every connected positive-diagonal medial query is a closed network of nonzero value. -/
theorem loopQuery_ne_zero {q : ℕ} {P : Presentation q} {L : RowLabels P 1}
    (T : RowTables L 1 1) (hq : 0 < q) (input : PlanarPottsInput) :
    holant P.palette (weightedQuery T input).val ≠ 0 := by
  rw [loopQuery_eq_tutteDiagonal T hq input]
  have hpositive : (0 : ℚ) < q := by exact_mod_cast hq
  have h := (algebraMap ℚ P.K).injective.ne
    (ne_of_gt (mul_pos hpositive (tutteDiagonal_pos input hq)))
  rwa [map_mul, map_natCast, tutteDiagonal_map, map_zero] at h

private def oneEdge : MapCode := ⟨2, id, Fin.rev⟩

/-- A closed positive-diagonal loop network with exactly one copy of the loop-site label. -/
theorem exists_nonzero_loopQuery {q : ℕ} {P : Presentation q} {L : RowLabels P 1}
    (T : RowTables L 1 1) (hq : 0 < q) :
    ∃ query : PlaneInput P, query.val.left.length = 1 ∧
      (∃ row ∈ query.val.left, row.label = L.siteLabel.val) ∧ holant P.palette query.val ≠ 0 := by
  let input : PlanarPottsInput := ⟨oneEdge, by decide⟩
  let query := weightedQuery T input
  have hlen : query.val.left.length = 1 := by
    rw [weightedQuery_leftLength T input]
    norm_num [input, oneEdge, MapCode.edgeCount]
  have hrow : ∃ row ∈ query.val.left, row.label = L.siteLabel.val := by
    let i : Fin query.val.left.length := ⟨0, by omega⟩
    exact ⟨query.val.left.get i, List.get_mem _ _,
      weightedQuery_leftLabel T input _ (List.get_mem _ _)⟩
  exact ⟨query, hlen, hrow, loopQuery_ne_zero T hq input⟩

end Undec.Medial
