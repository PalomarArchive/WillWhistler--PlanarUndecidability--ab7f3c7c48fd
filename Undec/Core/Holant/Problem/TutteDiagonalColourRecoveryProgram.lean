module

public import Undec.Core.Holant.Problem.TutteDiagonalColourRecovery
public import Undec.Core.Holant.Problem.TutteDiagonalShiftDigitsProgram
public import Mathlib.Tactic

/-!
# Reading the colouring sum from the costed digit pipeline

The source-paid monic-division and Horner-shift programs return
ascending signed coefficient vectors. This file identifies each
physical vector entry with the corresponding shifted rank-digit
coefficient and states the exact signed-sum decoder on those vectors.
The final signed-arithmetic TM2 machine is a separate obligation.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Polynomial

/-- A missing row or coefficient reads as zero, as polynomial
coefficients do outside their finite support. -/
def diagonalShiftedDigitCoefficient
    (digits : List (List ℤ)) (h exponent : ℕ) : ℤ :=
  ((digits[h]?).getD [])[exponent]?.getD 0

theorem diagonalShiftedDigitCoefficient_eq_coeff
    (digits : List (List ℤ)) (h exponent : ℕ) :
    diagonalShiftedDigitCoefficient digits h exponent =
      ((digits.map ascendingPolynomial)[h]?.getD 0).coeff exponent := by
  unfold diagonalShiftedDigitCoefficient
  rw [List.getElem?_map]
  cases hrow : digits[h]? with
  | none => simp
  | some row =>
      simp [ascendingPolynomial_coeff_getD]

/-- Every entry of the checked source-paid pipeline is the exact
rank/size coefficient count of the original public plane map. -/
theorem planarPottsDiagonal_publicSeries_shiftedDigitCoefficient
    (input : PlanarPottsInput) (h exponent : ℕ)
    (hh : h ≤
      (planarPottsSortedEdgeRepresentatives input.val).length) :
    let curve := planarPottsDiagonalRankPolynomial
      (seriesSubdivideAllPlanarPottsInput input
        (input.val.dartCount + 1))
    let m := (planarPottsSortedEdgeRepresentatives input.val).length
    diagonalShiftedDigitCoefficient
        (diagonalRecoverShiftedDigitsProgram.run
          ((input.val.dartCount + 1,
            (diagonalCurveCoefficients curve).reverse), m + 1))
        h exponent =
      ((tutteDiagonalRankDigit
        (planarPottsSortedOccurrenceGraph input).graphicRank
        ((planarPottsSortedOccurrenceGraph input).graphicRank Finset.univ)
        h).comp (X + C 1)).coeff exponent := by
  let curve := planarPottsDiagonalRankPolynomial
    (seriesSubdivideAllPlanarPottsInput input
      (input.val.dartCount + 1))
  let m := (planarPottsSortedEdgeRepresentatives input.val).length
  let vectors := diagonalRecoverShiftedDigitsProgram.run
    ((input.val.dartCount + 1,
      (diagonalCurveCoefficients curve).reverse), m + 1)
  have hmap := planarPottsDiagonal_publicSeries_costedShiftedDigits input
  have hget := congrArg
    (fun values : List (Polynomial ℤ) =>
      (values[h]?.getD 0).coeff exponent) hmap
  have hrank :
      (tutteDiagonalRankDigitListFrom
        (planarPottsSortedOccurrenceGraph input).graphicRank
        ((planarPottsSortedOccurrenceGraph input).graphicRank Finset.univ)
        0 (m + 1))[h]? =
        some (tutteDiagonalRankDigit
          (planarPottsSortedOccurrenceGraph input).graphicRank
          ((planarPottsSortedOccurrenceGraph input).graphicRank Finset.univ)
          h) := by
    simpa only [zero_add] using
      tutteDiagonalRankDigitListFrom_getElem?
        (planarPottsSortedOccurrenceGraph input).graphicRank
        ((planarPottsSortedOccurrenceGraph input).graphicRank Finset.univ)
        (m + 1) 0 h (by omega)
  have hright :
      (((tutteDiagonalRankDigitListFrom
          (planarPottsSortedOccurrenceGraph input).graphicRank
          ((planarPottsSortedOccurrenceGraph input).graphicRank Finset.univ)
          0 (m + 1)).map (fun digit : Polynomial ℤ =>
            digit.comp (X + C 1)))[h]?.getD 0) =
        (tutteDiagonalRankDigit
          (planarPottsSortedOccurrenceGraph input).graphicRank
          ((planarPottsSortedOccurrenceGraph input).graphicRank Finset.univ)
          h).comp (X + C 1) := by
    rw [List.getElem?_map, hrank]
    rfl
  change ((vectors.map ascendingPolynomial)[h]?.getD 0).coeff exponent =
    (((tutteDiagonalRankDigitListFrom
      (planarPottsSortedOccurrenceGraph input).graphicRank
      ((planarPottsSortedOccurrenceGraph input).graphicRank Finset.univ)
      0 (m + 1)).map (fun digit : Polynomial ℤ =>
        digit.comp (X + C 1)))[h]?.getD 0).coeff
        exponent at hget
  rw [hright] at hget
  change diagonalShiftedDigitCoefficient vectors h exponent = _
  rw [diagonalShiftedDigitCoefficient_eq_coeff]
  exact hget

/-- The one public curve answer determines the named three-colouring
count through the checked costed division/shift program and a finite
signed arithmetic expression. The public writer and response bounds
are proved separately; this theorem identifies the decoder's value. -/
theorem planarThreeColouringCount_eq_costedShiftedDigitSum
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
    (planarThreeColouringCount input : ℤ) =
      ∑ h ∈ Finset.range (m + 1),
        ∑ exponent ∈ Finset.range (2 * m + 1),
          diagonalShiftedDigitCoefficient vectors h exponent *
            (-1 : ℤ) ^ (m - h) *
            (3 : ℤ) ^ (V - (R + (m - h) - exponent) / 2) := by
  classical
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
  have hsemantic := planarThreeColouringCount_eq_shiftedRankDigitSum input
  change (planarThreeColouringCount input : ℤ) =
    ∑ h ∈ Finset.range (m + 1),
      ∑ exponent ∈ Finset.range (2 * m + 1),
        diagonalShiftedDigitCoefficient vectors h exponent *
          (-1 : ℤ) ^ (m - h) *
          (3 : ℤ) ^ (V - (R + (m - h) - exponent) / 2)
  rw [hsemantic]
  apply Finset.sum_congr rfl
  intro h hh
  apply Finset.sum_congr rfl
  intro exponent _
  rw [← planarPottsDiagonal_publicSeries_shiftedDigitCoefficient
    input h exponent (by
      have hlt : h < m + 1 := Finset.mem_range.mp hh
      dsimp only [m] at hlt
      omega)]

/-- The first physical shifted digit is exactly the monomial whose
exponent is the original graph's full-edge nullity. -/
theorem planarPottsDiagonal_publicSeries_firstShiftedVector_monomial
    (input : PlanarPottsInput) :
    let curve := planarPottsDiagonalRankPolynomial
      (seriesSubdivideAllPlanarPottsInput input
        (input.val.dartCount + 1))
    let graph := planarPottsSortedOccurrenceGraph input
    let m := (planarPottsSortedEdgeRepresentatives input.val).length
    let R := graph.graphicRank Finset.univ
    let vectors := diagonalRecoverShiftedDigitsProgram.run
      ((input.val.dartCount + 1,
        (diagonalCurveCoefficients curve).reverse), m + 1)
    ascendingPolynomial ((vectors[0]?).getD []) = X ^ (m - R) := by
  classical
  let curve := planarPottsDiagonalRankPolynomial
    (seriesSubdivideAllPlanarPottsInput input
      (input.val.dartCount + 1))
  let graph := planarPottsSortedOccurrenceGraph input
  let m := (planarPottsSortedEdgeRepresentatives input.val).length
  let R := graph.graphicRank Finset.univ
  let vectors := diagonalRecoverShiftedDigitsProgram.run
    ((input.val.dartCount + 1,
      (diagonalCurveCoefficients curve).reverse), m + 1)
  have hpoly :
      ascendingPolynomial ((vectors[0]?).getD []) =
        (tutteDiagonalRankDigit graph.graphicRank R 0).comp (X + C 1) := by
    ext exponent
    rw [ascendingPolynomial_coeff_getD]
    exact planarPottsDiagonal_publicSeries_shiftedDigitCoefficient
      input 0 exponent (by omega)
  have hfirst : tutteDiagonalRankDigit graph.graphicRank R 0 =
      (X - C (1 : ℤ)) ^ (m - R) := by
    simpa only [Fintype.card_fin] using
      tutteDiagonalRankDigit_zero_eq_fullEdgePower
        graph.graphicRank R rfl
  rw [hfirst, Polynomial.pow_comp] at hpoly
  have hshift : (X - C (1 : ℤ) : Polynomial ℤ).comp (X + C 1) = X := by
    simp
  rw [hshift] at hpoly
  exact hpoly

/-- The first physical shifted digit exposes the full graphic rank.
A source-paid first-occurrence scanner will read the monomial exponent
directly from its finite coefficient row. -/
theorem planarPottsDiagonal_publicSeries_firstShiftedVector_fullRank
    (input : PlanarPottsInput) :
    let curve := planarPottsDiagonalRankPolynomial
      (seriesSubdivideAllPlanarPottsInput input
        (input.val.dartCount + 1))
    let graph := planarPottsSortedOccurrenceGraph input
    let m := (planarPottsSortedEdgeRepresentatives input.val).length
    let R := graph.graphicRank Finset.univ
    let vectors := diagonalRecoverShiftedDigitsProgram.run
      ((input.val.dartCount + 1,
        (diagonalCurveCoefficients curve).reverse), m + 1)
    m - (ascendingPolynomial ((vectors[0]?).getD [])).natDegree = R := by
  classical
  let curve := planarPottsDiagonalRankPolynomial
    (seriesSubdivideAllPlanarPottsInput input
      (input.val.dartCount + 1))
  let graph := planarPottsSortedOccurrenceGraph input
  let m := (planarPottsSortedEdgeRepresentatives input.val).length
  let R := graph.graphicRank Finset.univ
  let vectors := diagonalRecoverShiftedDigitsProgram.run
    ((input.val.dartCount + 1,
      (diagonalCurveCoefficients curve).reverse), m + 1)
  have hpoly :=
    planarPottsDiagonal_publicSeries_firstShiftedVector_monomial input
  have hdegree := congrArg Polynomial.natDegree hpoly
  have hfull : R ≤ m := by
    simpa [R, m, graph] using
      graph.graphicRank_le_selectedCard Finset.univ
  change (ascendingPolynomial ((vectors[0]?).getD [])).natDegree =
    ((X : Polynomial ℤ) ^ (m - R)).natDegree at hdegree
  change m - (ascendingPolynomial ((vectors[0]?).getD [])).natDegree = R
  rw [hdegree]
  simp only [Polynomial.natDegree_X_pow]
  omega

end Undec.Core.Holant.Problem
