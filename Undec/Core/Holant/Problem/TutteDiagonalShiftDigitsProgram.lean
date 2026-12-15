module

public import Undec.Core.Holant.Problem.TutteDiagonalShiftFoldSize
public import Undec.Core.Holant.Problem.TutteDiagonalDigitFoldSize
public import Undec.Core.Holant.Complexity.Structured.FramedListMap
public import Mathlib.Tactic

/-!
# Shifting every recovered rank digit

The nested framed-list map applies the checked source-paid Horner
machine to each descending digit vector. Composing it with the
source-paid division fold gives one standard-TM2 program whose output
contains the coefficients of every rank digit after `t=1+s`.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Polynomial
open Undec.Core.Holant.Complexity.Structured

local notation "I" => intBitEncoding
local notation "IL" => listBitEncoding I
local notation "Digits" => listBitEncoding IL
local notation "Packet" => prodBitEncoding natBitEncoding IL
local notation "Input" => prodBitEncoding Packet unaryNatBitEncoding

/-- Apply the costed Horner shift to each recovered descending digit
vector, returning ascending coefficient vectors. -/
noncomputable def diagonalShiftDigitsProgram :
    Program (List (List ℤ)) (List (List ℤ)) Digits Digits :=
  mapFramedList diagonalShiftFoldProgram

@[simp] theorem diagonalShiftDigitsProgram_run
    (digits : List (List ℤ)) :
    diagonalShiftDigitsProgram.run digits =
      digits.map diagonalShiftFoldProgram.run := rfl

/-- The complete source-paid division/shift pipeline. -/
noncomputable def diagonalRecoverShiftedDigitsProgram :
    Program ((ℕ × List ℤ) × ℕ) (List (List ℤ))
      Input Digits :=
  diagonalShiftDigitsProgram.comp
    ((projectFirst Digits IL).comp diagonalMonicDigitFoldProgram)

@[simp] theorem diagonalRecoverShiftedDigitsProgram_run
    (k : ℕ) (coefficients : List ℤ) (count : ℕ) :
    diagonalRecoverShiftedDigitsProgram.run
      ((k, coefficients), count) =
      (diagonalMonicDigitFoldProgram.run
        ((k, coefficients), count)).1.map
          diagonalShiftFoldProgram.run := rfl

/-- Each output ascending vector has precisely the shifted polynomial
of the corresponding monic remainder. -/
theorem diagonalRecoverShiftedDigitsProgram_polynomial_correct
    (k : ℕ) (coefficients : List ℤ) (count : ℕ) :
    (diagonalRecoverShiftedDigitsProgram.run
      ((k, coefficients), count)).map ascendingPolynomial =
      (Undec.Core.Holant.Core.monicPolynomialDigits
        (diagonalSeriesBase k) count
          (descendingPolynomial coefficients)).map
            (fun digit => digit.comp (X + C 1)) := by
  rw [diagonalRecoverShiftedDigitsProgram_run]
  rw [List.map_map]
  have hfunctions :
      (ascendingPolynomial ∘ diagonalShiftFoldProgram.run) =
        ((fun digit : Polynomial ℤ => digit.comp (X + C 1)) ∘
          descendingPolynomial) := by
    funext digit
    exact diagonalShiftFoldProgram_polynomial_correct digit
  rw [hfunctions]
  rw [← List.map_map]
  rw [diagonalMonicDigitFoldProgram_polynomial_correct]

/-- The actual public series writer's answer is transformed by a
standard-TM2 program into all rank-digit coefficient vectors after
the substitution `t=1+s`. -/
theorem planarPottsDiagonal_publicSeries_costedShiftedDigits
    (input : PlanarPottsInput) :
    let curve := planarPottsDiagonalRankPolynomial
      (seriesSubdivideAllPlanarPottsInput input
        (input.val.dartCount + 1))
    let m := (planarPottsSortedEdgeRepresentatives input.val).length
    (diagonalRecoverShiftedDigitsProgram.run
      ((input.val.dartCount + 1,
          (diagonalCurveCoefficients curve).reverse),
        m + 1)).map ascendingPolynomial =
      (tutteDiagonalRankDigitListFrom
        (planarPottsSortedOccurrenceGraph input).graphicRank
        ((planarPottsSortedOccurrenceGraph input).graphicRank Finset.univ)
        0 (m + 1)).map (fun digit => digit.comp (X + C 1)) := by
  dsimp only
  rw [diagonalRecoverShiftedDigitsProgram_polynomial_correct]
  rw [descendingPolynomial_reverse_eq_ascendingPolynomial,
    ascendingPolynomial_diagonalCurveCoefficients]
  rw [planarPottsDiagonal_seriesOutput_recover_rankDigits
    input (input.val.dartCount + 1)
      (planarPottsSeriesPublicWord_digitGap input)]

end Undec.Core.Holant.Problem
