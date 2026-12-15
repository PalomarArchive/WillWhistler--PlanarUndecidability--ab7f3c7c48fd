module

public import Undec.Core.Holant.Problem.PlanarPottsDiagonalFullRankDigit
public import Undec.Core.Holant.Problem.PlanarPottsFixedScalarSeriesValue
public import Undec.Core.Holant.Problem.FiniteMultigraphGraphicRankBounds
public import Mathlib.Tactic

/-!
# Chromatic count from shifted diagonal rank digits

The public all-edge series curve determines the original graph's
rank digits. Shifting each digit by one gives a nonnegative table
indexed by original edge-set size and rank exponent. A finite signed
sum of that table is exactly the original three-colouring count.
This theorem is the semantic specification for the costed final
arithmetic machine; it does not claim that the curve oracle is a
fixed-scalar oracle.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Polynomial
open EdgeOccurrenceGraph

variable {E : Type*} [Fintype E]

/-- The shifted rank-digit coefficient table may be summed with any
integer weight. The two finite ranges cover every possible subset
size and rank exponent. -/
theorem tutteDiagonalShiftedDigits_weightedSum
    (rank : Finset E → ℕ) (fullRank : ℕ)
    (hfull : fullRank ≤ Fintype.card E)
    (weight : ℕ → ℕ → ℤ) :
    (∑ h ∈ Finset.range (Fintype.card E + 1),
      ∑ exponent ∈ Finset.range (2 * Fintype.card E + 1),
        ((tutteDiagonalRankDigit rank fullRank h).comp
          (X + C 1)).coeff exponent * weight h exponent) =
      ∑ selected : Finset E,
        weight (Fintype.card E - selected.card)
          (fullRank + selected.card - 2 * rank selected) := by
  classical
  simp_rw [tutteDiagonalRankDigit_shift_coeff, Finset.sum_mul]
  calc
    (∑ h ∈ Finset.range (Fintype.card E + 1),
      ∑ exponent ∈ Finset.range (2 * Fintype.card E + 1),
        ∑ selected : Finset E,
          (if Fintype.card E - selected.card = h ∧
              fullRank + selected.card - 2 * rank selected = exponent
            then (1 : ℤ) else 0) * weight h exponent) =
      ∑ h ∈ Finset.range (Fintype.card E + 1),
        ∑ selected : Finset E,
          ∑ exponent ∈ Finset.range (2 * Fintype.card E + 1),
            (if Fintype.card E - selected.card = h ∧
                fullRank + selected.card - 2 * rank selected = exponent
              then (1 : ℤ) else 0) * weight h exponent := by
          apply Finset.sum_congr rfl
          intro h _
          rw [Finset.sum_comm]
    _ =
      ∑ selected : Finset E,
        ∑ h ∈ Finset.range (Fintype.card E + 1),
          ∑ exponent ∈ Finset.range (2 * Fintype.card E + 1),
            (if Fintype.card E - selected.card = h ∧
                fullRank + selected.card - 2 * rank selected = exponent
              then (1 : ℤ) else 0) * weight h exponent := by
          rw [Finset.sum_comm]
    _ = ∑ selected : Finset E,
          weight (Fintype.card E - selected.card)
            (fullRank + selected.card - 2 * rank selected) := by
      apply Finset.sum_congr rfl
      intro selected _
      have hcard : selected.card ≤ Fintype.card E :=
        Finset.card_le_univ selected
      have hexponent :
          fullRank + selected.card - 2 * rank selected ≤
            2 * Fintype.card E := by omega
      have hh : Fintype.card E - selected.card ∈
          Finset.range (Fintype.card E + 1) := by
        simp only [Finset.mem_range]
        omega
      have he : fullRank + selected.card - 2 * rank selected ∈
          Finset.range (2 * Fintype.card E + 1) := by
        simp only [Finset.mem_range]
        omega
      simp only [ite_mul, one_mul, zero_mul]
      calc
        (∑ h ∈ Finset.range (Fintype.card E + 1),
          ∑ exponent ∈ Finset.range (2 * Fintype.card E + 1),
            if Fintype.card E - selected.card = h ∧
                fullRank + selected.card - 2 * rank selected = exponent
              then weight h exponent else 0) =
          ∑ h ∈ Finset.range (Fintype.card E + 1),
            if Fintype.card E - selected.card = h then
              weight h (fullRank + selected.card - 2 * rank selected)
            else 0 := by
              apply Finset.sum_congr rfl
              intro h _
              by_cases hmatch : Fintype.card E - selected.card = h
              · simp [hmatch, he]
              · simp [hmatch]
        _ = weight (Fintype.card E - selected.card)
              (fullRank + selected.card - 2 * rank selected) := by
              simp [hh]

/-- The signed finite sum of shifted rank-digit coefficients computes
the chromatic count of a public plane map. `R` is the full graphic
rank and `V` is its number of rotation orbits. -/
theorem planarThreeColouringCount_eq_shiftedRankDigitSum
    (input : PlanarPottsInput) :
    let graph := planarPottsSortedOccurrenceGraph input
    let m := (planarPottsSortedEdgeRepresentatives input.val).length
    let V := planarPottsCanonicalVertexCount input
    let R := graph.graphicRank Finset.univ
    (planarThreeColouringCount input : ℤ) =
      ∑ h ∈ Finset.range (m + 1),
        ∑ exponent ∈ Finset.range (2 * m + 1),
          ((tutteDiagonalRankDigit graph.graphicRank R h).comp
            (X + C 1)).coeff exponent *
            (-1 : ℤ) ^ (m - h) *
            (3 : ℤ) ^ (V - (R + (m - h) - exponent) / 2) := by
  classical
  let graph := planarPottsSortedOccurrenceGraph input
  let m := (planarPottsSortedEdgeRepresentatives input.val).length
  let V := planarPottsCanonicalVertexCount input
  let R := graph.graphicRank Finset.univ
  have hfull : R ≤ m := by
    simpa [R, m, graph] using graph.graphicRank_le_selectedCard Finset.univ
  have hweighted := tutteDiagonalShiftedDigits_weightedSum
    graph.graphicRank R (by simpa only [Fintype.card_fin] using hfull)
    (fun h exponent =>
      (-1 : ℤ) ^ (m - h) *
        (3 : ℤ) ^ (V - (R + (m - h) - exponent) / 2))
  have hpoint :
      (planarThreeColouringCount input : ℤ) =
        ∑ selected : Finset (Fin m),
          (3 : ℤ) ^ graph.componentCount selected *
            (-1 : ℤ) ^ selected.card := by
    rw [← planarQColouringCount_three]
    rw [← planarPottsQPointValue_neg_one ℤ 3 input]
    rw [planarPottsQPointValue_eq_sortedGraphComponentSum]
    rfl
  have hweighted' :
      (∑ h ∈ Finset.range (m + 1),
        ∑ exponent ∈ Finset.range (2 * m + 1),
          ((tutteDiagonalRankDigit graph.graphicRank R h).comp
            (X + C 1)).coeff exponent *
            (-1 : ℤ) ^ (m - h) *
            (3 : ℤ) ^ (V - (R + (m - h) - exponent) / 2)) =
        ∑ selected : Finset (Fin m),
          (-1 : ℤ) ^ (m - (m - selected.card)) *
            (3 : ℤ) ^
              (V - (R + (m - (m - selected.card)) -
                (R + selected.card - 2 * graph.graphicRank selected)) / 2) := by
    simpa only [Fintype.card_fin, mul_assoc] using hweighted
  change (planarThreeColouringCount input : ℤ) =
    ∑ h ∈ Finset.range (m + 1),
      ∑ exponent ∈ Finset.range (2 * m + 1),
        ((tutteDiagonalRankDigit graph.graphicRank R h).comp
          (X + C 1)).coeff exponent *
          (-1 : ℤ) ^ (m - h) *
          (3 : ℤ) ^ (V - (R + (m - h) - exponent) / 2)
  rw [hpoint, hweighted']
  apply Finset.sum_congr rfl
  intro selected _
  have hcard : selected.card ≤ m := by
    simpa [m] using Finset.card_le_univ selected
  have hdiag : 2 * graph.graphicRank selected ≤
      R + selected.card := by
    exact graph.graphicRank_diagonalBound selected
  have hcomponents : graph.componentCount selected ≤ V := by
    simpa [V] using graph.componentCount_le_card selected
  have hpower :
      V - (R + (m - (m - selected.card)) -
        (R + selected.card - 2 * graph.graphicRank selected)) / 2 =
      graph.componentCount selected := by
    have hselectedRank : graph.graphicRank selected =
        V - graph.componentCount selected := by
      simp [EdgeOccurrenceGraph.graphicRank, V, graph]
    rw [hselectedRank]
    have hR : R = V - graph.componentCount Finset.univ := by
      simp [R, EdgeOccurrenceGraph.graphicRank, V, graph]
    rw [hR]
    omega
  rw [hpower]
  have hsign : m - (m - selected.card) = selected.card := by omega
  rw [hsign]
  ring

end Undec.Core.Holant.Problem
