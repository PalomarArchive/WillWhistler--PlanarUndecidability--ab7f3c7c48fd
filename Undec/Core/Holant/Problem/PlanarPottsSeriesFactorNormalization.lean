module

public import Undec.Core.Holant.Problem.PlanarPottsFixedScalarSeriesValue
public import Undec.Core.Holant.Problem.PlanarPottsFixedScalarExpansionAlgebra
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

/-!
# Normalizing the public fixed-scalar series identity

The all-edge series theorem initially expresses the local incomplete
path factor as a sum over proper edge subsets. The binomial identity
below identifies it with the rational field factor used by the
generic JVW series node. No nonzero premise is needed for the ring
identity; field division and cancellation are kept explicit.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- The proper-subset path factor is the whole binomial expansion
minus the fully selected path, divided only after this ring identity
is established. -/
theorem pottsScalarIncompletePathWeight_mul_q
    {K : Type*} [CommRing K] (q : ℕ) (v : K) (k : ℕ) :
    (q : K) * pottsScalarIncompletePathWeight q v k +
      v ^ (k + 1) = ((q : K) + v) ^ (k + 1) := by
  classical
  let f : Finset (Fin (k + 1)) → K :=
    fun choice => v ^ choice.card *
      (q : K) ^ ((k + 1) - choice.card)
  have hsum :
      (∑ choice : Finset (Fin (k + 1)), f choice) =
        ((q : K) + v) ^ (k + 1) := by
    simpa only [f, Fintype.card_fin, add_comm] using
      (Fintype.sum_pow_mul_eq_add_pow
        (Fin (k + 1)) v (q : K))
  have hproper :
      ∀ choice ∈
        (Finset.univ : Finset (Finset (Fin (k + 1)))).erase
          Finset.univ,
        f choice =
          (q : K) * ((q : K) ^ (k - choice.card) *
            v ^ choice.card) := by
    intro choice hchoice
    have hne : choice ≠ Finset.univ :=
      (Finset.mem_erase.mp hchoice).1
    have hcard : choice.card ≤ k := by
      have hle := Finset.card_le_univ choice
      have hunivcard :
          (Finset.univ : Finset (Fin (k + 1))).card = k + 1 := by
        simp
      have hstrict : choice.card < k + 1 := by
        by_contra h
        have heq : choice = Finset.univ :=
          Finset.eq_of_subset_of_card_le
            (Finset.subset_univ choice) (by
              rw [hunivcard]
              omega)
        exact hne heq
      omega
    dsimp [f]
    have hexp : k + 1 - choice.card =
        (k - choice.card) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  have hsplit :
      ∑ choice : Finset (Fin (k + 1)), f choice =
        (∑ choice ∈
          (Finset.univ : Finset (Finset (Fin (k + 1)))).erase
            Finset.univ, f choice) +
          f Finset.univ := by
    exact (Finset.sum_erase_add
      (s := (Finset.univ : Finset (Finset (Fin (k + 1)))))
      (a := Finset.univ) (f := f)
      (Finset.mem_univ _)).symm
  have hfirst :
      (∑ choice ∈
        (Finset.univ : Finset (Finset (Fin (k + 1)))).erase
          Finset.univ, f choice) =
        (q : K) * pottsScalarIncompletePathWeight q v k := by
    unfold pottsScalarIncompletePathWeight
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro choice hchoice
    rw [hproper choice hchoice]
  have hlast : f (Finset.univ : Finset (Fin (k + 1))) =
      v ^ (k + 1) := by
    simp [f]
  rw [hsplit, hfirst, hlast] at hsum
  exact hsum

/-- Over a field with nonzero spin count, the finite proper-subset
factor is exactly the quotient defining the effective series edge. -/
theorem pottsScalarIncompletePathWeight_eq_factor
    {K : Type*} [Field K] (q : ℕ) (v : K) (k : ℕ)
    (hq : (q : K) ≠ 0) :
    pottsScalarIncompletePathWeight q v k =
      pottsScalarSeriesFactor (q : K) v (k + 1) := by
  have hmass := pottsScalarIncompletePathWeight_mul_q q v k
  have hfactor := pottsScalarSeriesFactor_mul
    (q : K) v (k + 1) hq
  apply mul_left_cancel₀ hq
  linear_combination hmass - hfactor

/-- If the local path factor is nonzero, the certified all-edge
series output is its `m`th power times the original point at the
effective series weight. This is the exact normalization needed before
interpolation; no graph restriction excludes loops or bridges. -/
theorem planarPottsQPointValue_seriesOutput_normalized
    {K : Type*} [Field K] (q : ℕ) (v : K)
    (input : PlanarPottsInput) (k : ℕ)
    (hq : (q : K) ≠ 0)
    (hfactor : pottsScalarSeriesFactor
      (q : K) v (k + 1) ≠ 0) :
    planarPottsQPointValue K q v
        (seriesSubdivideAllPlanarPottsInput input k) =
      (pottsScalarSeriesFactor (q : K) v (k + 1)) ^
          (planarPottsSortedEdgeRepresentatives input.val).length *
        planarPottsQPointValue K q
          (pottsScalarSeriesWeight (q : K) v (k + 1)) input := by
  classical
  let m := (planarPottsSortedEdgeRepresentatives input.val).length
  let factor := pottsScalarSeriesFactor (q : K) v (k + 1)
  let edgePower := v ^ (k + 1)
  have hlocal : pottsScalarIncompletePathWeight q v k = factor :=
    pottsScalarIncompletePathWeight_eq_factor q v k hq
  have hcancel (card : ℕ) :
      factor ^ card * (edgePower / factor) ^ card =
        edgePower ^ card := by
    rw [← mul_pow]
    have hbase : factor * (edgePower / factor) = edgePower := by
      have hf : factor ≠ 0 := hfactor
      calc
        factor * (edgePower / factor) =
          (factor * factor⁻¹) * edgePower := by
            rw [div_eq_mul_inv]
            ring
        _ = edgePower := by simp [hf]
    rw [hbase]
  rw [planarPottsQPointValue_seriesOutput,
    planarPottsQPointValue_eq_sortedGraphComponentSum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro selected _
  have hcard : selected.card ≤ m := by
    simpa [m] using Finset.card_le_univ selected
  have hdecompose : m = selected.card + (m - selected.card) := by
    omega
  change
    (q : K) ^
        (planarPottsSortedOccurrenceGraph input).componentCount selected *
      edgePower ^ selected.card *
        (pottsScalarIncompletePathWeight q v k) ^
          (m - selected.card) =
    factor ^ m *
      ((q : K) ^
        (planarPottsSortedOccurrenceGraph input).componentCount selected *
          (pottsScalarSeriesWeight (q : K) v (k + 1)) ^
            selected.card)
  rw [hlocal]
  change _ = factor ^ m *
    ((q : K) ^
      (planarPottsSortedOccurrenceGraph input).componentCount selected *
        (edgePower / factor) ^ selected.card)
  have hpow : factor ^ m =
      factor ^ selected.card * factor ^ (m - selected.card) := by
    calc
      factor ^ m =
          factor ^ (selected.card + (m - selected.card)) :=
            congrArg (factor ^ ·) hdecompose
      _ = factor ^ selected.card * factor ^ (m - selected.card) :=
        pow_add factor selected.card (m - selected.card)
  rw [hpow]
  rw [← hcancel selected.card]
  ring

end Undec.Core.Holant.Problem
