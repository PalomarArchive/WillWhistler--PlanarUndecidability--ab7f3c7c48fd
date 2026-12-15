module

public import Undec.Core.Holant.Problem.TutteDiagonalColourSignedSumProgram
public import Undec.Core.Holant.Problem.TutteDiagonalDigitIteration
public import Undec.Core.Holant.Problem.TutteDiagonalShiftFoldSize
public import Mathlib.Tactic

/-!
# The physical signed decoder computes three-colourings

The costed decoder traverses exactly the coefficient frames actually
returned by the monic-division and Horner-shift programs. This file
identifies its finite sum with the mathematical chromatic sum. The
fixed-scalar Potts oracle and encoded reduction remain separate.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Complexity.Structured
open Potts

/-- The costed division/shift pipeline returns exactly the requested
number of rows, even if the final quotient vanishes. -/
theorem diagonalRecoverShiftedDigitsProgram_length
    (k : ℕ) (coefficients : List ℤ) (count : ℕ) :
    (diagonalRecoverShiftedDigitsProgram.run
      ((k, coefficients), count)).length = count := by
  rw [diagonalRecoverShiftedDigitsProgram_run,
    List.length_map, diagonalMonicDigitFoldProgram_correct]
  exact diagonalMonicDigitSteps_length k count coefficients

/-- A shifted row has no more coefficient frames than the supplied
geometric-base degree. -/
theorem diagonalRecoverShiftedDigitsProgram_row_length_le
    (k : ℕ) (coefficients : List ℤ) (count : ℕ) :
    ∀ row ∈ diagonalRecoverShiftedDigitsProgram.run
      ((k, coefficients), count), row.length ≤ k := by
  rw [diagonalRecoverShiftedDigitsProgram_run,
    diagonalMonicDigitFoldProgram_correct]
  intro row hrow
  obtain ⟨digit, hdigit, rfl⟩ := List.mem_map.mp hrow
  rw [diagonalShiftFoldProgram_length]
  exact diagonalMonicDigitSteps_row_length_le
    k count coefficients digit hdigit

/-- At a certified public input, the physical signed-sum machine
returns exactly the named three-colouring count. The source tables,
edge count, vertex count, full rank and shifted digit vectors are
supplied in the input packet; separate source-paid programs compute
those fields from the public curve answer. -/
theorem diagonalColourSignedSumProgram_source
    (input : PlanarPottsInput) :
    let curve := planarPottsDiagonalRankPolynomial
      (seriesSubdivideAllPlanarPottsInput input
        (input.val.dartCount + 1))
    let graph := planarPottsSortedOccurrenceGraph input
    let m := (planarPottsSortedEdgeRepresentatives input.val).length
    let V := planarPottsCanonicalVertexCount input
    let R := graph.graphicRank Finset.univ
    let vectors := diagonalRecoverShiftedDigitsProgram.run
      ((input.val.dartCount + 1,
        (diagonalCurveCoefficients curve).reverse), m + 1)
    diagonalColourSignedSumProgram.run
      ((((numericPottsTables input, (m, V)), R), vectors)) =
        (planarThreeColouringCount input : ℤ) := by
  let curve := planarPottsDiagonalRankPolynomial
    (seriesSubdivideAllPlanarPottsInput input
      (input.val.dartCount + 1))
  let graph := planarPottsSortedOccurrenceGraph input
  let m := (planarPottsSortedEdgeRepresentatives input.val).length
  let V := planarPottsCanonicalVertexCount input
  let R := graph.graphicRank Finset.univ
  let vectors := diagonalRecoverShiftedDigitsProgram.run
    ((input.val.dartCount + 1,
      (diagonalCurveCoefficients curve).reverse), m + 1)
  have hrows : vectors.length = m + 1 := by
    exact diagonalRecoverShiftedDigitsProgram_length
      (input.val.dartCount + 1)
      (diagonalCurveCoefficients curve).reverse (m + 1)
  have hdegree : input.val.dartCount + 1 = 2 * m + 1 := by
    have hcount :=
      planarPottsEdgeRepresentatives_two_mul_card_eq_dartCount
        input.val input.property.1
    dsimp only [m]
    rw [planarPottsSortedEdgeRepresentatives_length]
    omega
  have hrowBound :
      ∀ h < vectors.length,
        (vectors[h]?.getD []).length ≤ 2 * m + 1 := by
    intro h hh
    have hmem : vectors[h]?.getD [] ∈ vectors := by
      have hget : vectors[h]? = some vectors[h] := by simp [hh]
      rw [hget]
      simp
    rw [← hdegree]
    exact diagonalRecoverShiftedDigitsProgram_row_length_le
      (input.val.dartCount + 1)
      (diagonalCurveCoefficients curve).reverse (m + 1)
      _ hmem
  have hsemantic := planarThreeColouringCount_eq_costedShiftedDigitSum input
  change diagonalColourSignedSumProgram.run
    ((((numericPottsTables input, (m, V)), R), vectors)) =
      (planarThreeColouringCount input : ℤ)
  rw [diagonalColourSignedSumProgram_eq_rangeSum, hrows]
  symm
  rw [hsemantic]
  apply Finset.sum_congr rfl
  intro h hh
  have hh' : h < vectors.length := by
    rw [hrows]
    exact Finset.mem_range.mp hh
  let row := vectors[h]?.getD []
  have hbound : row.length ≤ 2 * m + 1 := hrowBound h hh'
  calc
    (∑ exponent ∈ Finset.range (2 * m + 1),
      diagonalShiftedDigitCoefficient vectors h exponent *
        (-1 : ℤ) ^ (m - h) *
        (3 : ℤ) ^ (V - (R + (m - h) - exponent) / 2)) =
      ∑ exponent ∈ Finset.range row.length,
        diagonalShiftedDigitCoefficient vectors h exponent *
          (-1 : ℤ) ^ (m - h) *
          (3 : ℤ) ^ (V - (R + (m - h) - exponent) / 2) := by
        symm
        apply Finset.sum_subset
          (Finset.range_subset_range.mpr hbound)
        intro exponent hlarge hsmall
        have hge : row.length ≤ exponent := by
          simpa only [Finset.mem_range, not_lt] using hsmall
        have hnone : row[exponent]? = none :=
          List.getElem?_eq_none hge
        simp [diagonalShiftedDigitCoefficient, row, hnone]
    _ = ∑ exponent ∈ Finset.range row.length,
      diagonalColourTermProgram.run
        ((numericPottsTables input,
          (((m, h), (R, exponent)), V)),
          diagonalShiftedDigitCoefficient vectors h exponent) := by
        apply Finset.sum_congr rfl
        intro exponent _
        rw [diagonalColourTermProgram_source]
        rfl

end Undec.Core.Holant.Problem
