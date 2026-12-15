module

public import Undec.Core.Holant.Problem.TutteDiagonalCurveDivisionBridge
public import Undec.Core.Holant.Core.MonicPolynomialDigits
public import Undec.Core.Holant.Problem.PlanarPottsSeriesPublicGap
public import Mathlib.Tactic

/-!
# Successive costed geometric-base divisions

Each call to `diagonalMonicDivideProgram` is already a source-paid
standard-TM2 computation. This file specifies the successive calls
needed to recover rank digits and identifies their exact polynomial
meaning. The outer source-paid fold is a separate construction.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Polynomial
open Undec.Core.Holant.Core

/-- Perform a fixed number of complete geometric-base divisions.
Each remainder is retained in descending coefficient order; the
final quotient is returned separately. -/
noncomputable def diagonalMonicDigitSteps
    (k : ℕ) : ℕ → List ℤ → List (List ℤ) × List ℤ
  | 0, coefficients => ([], coefficients)
  | count + 1, coefficients =>
      let division := diagonalMonicDivideProgram.run (k, coefficients)
      let rest := diagonalMonicDigitSteps k count division.1
      (division.2 :: rest.1, rest.2)

/-- The retained remainder vectors are exactly mathlib's recovered
low-degree polynomial digits, in their original order. No low-degree
assumption is needed for this identity. -/
theorem diagonalMonicDigitSteps_polynomial_correct
    (k count : ℕ) (coefficients : List ℤ) :
    (diagonalMonicDigitSteps k count coefficients).1.map
        descendingPolynomial =
      monicPolynomialDigits (diagonalSeriesBase k) count
        (descendingPolynomial coefficients) := by
  induction count generalizing coefficients with
  | zero => rfl
  | succ count ih =>
      let division := diagonalMonicDivideProgram.run (k, coefficients)
      obtain ⟨hquotient, hremainder⟩ :=
        diagonalMonicDivideProgram_polynomial_correct k coefficients
      have hrest := ih division.1
      change
        descendingPolynomial division.2 ::
          (diagonalMonicDigitSteps k count division.1).1.map
            descendingPolynomial =
          (descendingPolynomial coefficients %ₘ diagonalSeriesBase k) ::
            monicPolynomialDigits (diagonalSeriesBase k) count
              (descendingPolynomial coefficients /ₘ diagonalSeriesBase k)
      rw [hremainder, hrest, hquotient]

/-- The complete successive division output has exactly the requested
number of digit vectors, including after a zero quotient. -/
theorem diagonalMonicDigitSteps_length
    (k count : ℕ) (coefficients : List ℤ) :
    (diagonalMonicDigitSteps k count coefficients).1.length = count := by
  induction count generalizing coefficients with
  | zero => rfl
  | succ count ih =>
      simp only [diagonalMonicDigitSteps, List.length_cons]
      exact congrArg Nat.succ (ih
        (diagonalMonicDivideProgram.run (k, coefficients)).1)

/-- Every retained remainder has at most the supplied base degree
many physical coefficient frames. -/
theorem diagonalMonicDigitSteps_row_length_le
    (k count : ℕ) (coefficients : List ℤ) :
    ∀ row ∈ (diagonalMonicDigitSteps k count coefficients).1,
      row.length ≤ k := by
  induction count generalizing coefficients with
  | zero =>
      simp [diagonalMonicDigitSteps]
  | succ count ih =>
      intro row hrow
      simp only [diagonalMonicDigitSteps, List.mem_cons] at hrow
      rcases hrow with rfl | hrow
      · rw [diagonalMonicDivideProgram_correct]
        have hlen := (diagonalMonicDivide_correct k coefficients).2.1
        omega
      · exact ih _ row hrow

/-- Successive calls of the checked physical division machine recover
the exact rank digits of the public all-edge series curve whenever the
subdivision count exceeds the proved digit-separation threshold. -/
theorem planarPottsDiagonal_seriesOutput_physicalDigitCalls
    (input : PlanarPottsInput) (k : ℕ)
    (hk : 2 * (planarPottsSortedEdgeRepresentatives input.val).length < k) :
    (diagonalMonicDigitSteps k
      ((planarPottsSortedEdgeRepresentatives input.val).length + 1)
      (diagonalCurveCoefficients
        (planarPottsDiagonalRankPolynomial
          (seriesSubdivideAllPlanarPottsInput input k))).reverse).1.map
        descendingPolynomial =
      tutteDiagonalRankDigitListFrom
        (planarPottsSortedOccurrenceGraph input).graphicRank
        ((planarPottsSortedOccurrenceGraph input).graphicRank Finset.univ)
        0 ((planarPottsSortedEdgeRepresentatives input.val).length + 1) := by
  rw [diagonalMonicDigitSteps_polynomial_correct]
  rw [descendingPolynomial_reverse_eq_ascendingPolynomial,
    ascendingPolynomial_diagonalCurveCoefficients]
  exact planarPottsDiagonal_seriesOutput_recover_rankDigits
    input k hk

/-- The source-paid public writer fixes the subdivision count at
`dartCount+1`; its exact curve answer therefore recovers every rank
digit by successive physical division calls. -/
theorem planarPottsDiagonal_publicSeries_physicalDigitCalls
    (input : PlanarPottsInput) :
    (diagonalMonicDigitSteps (input.val.dartCount + 1)
      ((planarPottsSortedEdgeRepresentatives input.val).length + 1)
      (diagonalCurveCoefficients
        (planarPottsDiagonalRankPolynomial
          (seriesSubdivideAllPlanarPottsInput input
            (input.val.dartCount + 1)))).reverse).1.map
        descendingPolynomial =
      tutteDiagonalRankDigitListFrom
        (planarPottsSortedOccurrenceGraph input).graphicRank
        ((planarPottsSortedOccurrenceGraph input).graphicRank Finset.univ)
        0 ((planarPottsSortedEdgeRepresentatives input.val).length + 1) :=
  planarPottsDiagonal_seriesOutput_physicalDigitCalls
    input (input.val.dartCount + 1)
      (planarPottsSeriesPublicWord_digitGap input)

end Undec.Core.Holant.Problem
