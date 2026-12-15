module

public import Undec.Core.Holant.Problem.TutteDiagonalCurveEncoding
public import Undec.Core.Holant.Problem.PlanarPottsSeriesPublicWordProgram
public import Mathlib.Tactic

/-!
# Public response size for the diagonal curve oracle

The full polynomial response has a canonical signed-coefficient word.
Its length is polynomial in the original public map word after the
checked all-edge series transformation. This is not a scalar oracle.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Problem

theorem seriesOutput_diagonalCurve_response_length_le
    (input : PlanarPottsInput) :
    (encodeDiagonalCurve
      (planarPottsDiagonalRankPolynomial
        (seriesSubdivideAllPlanarPottsInput input
          (input.val.dartCount + 1)))).length ≤
      100 * ((encodePlanarPottsInput input).length + 1) ^ 4 + 2 := by
  let output := seriesSubdivideAllPlanarPottsInput input
    (input.val.dartCount + 1)
  let M := (planarPottsSortedEdgeRepresentatives output.val).length
  let L := (encodePlanarPottsInput input).length
  let t := (L + 1) ^ 2
  have hresponse :=
    planarPottsDiagonalRankPolynomial_word_length_le output
  change (encodeDiagonalCurve
    (planarPottsDiagonalRankPolynomial output)).length ≤
      2 + 2 * (2 * M + 1) * (3 * M + 3) at hresponse
  have hM : M ≤ output.val.dartCount := by
    change (planarPottsSortedEdgeRepresentatives output.val).length ≤
      output.val.dartCount
    rw [planarPottsSortedEdgeRepresentatives_length]
    have h := Finset.card_le_card
      (Finset.subset_univ
        (planarPottsEdgeRepresentatives output.val))
    simpa using h
  have houtput := seriesAll_dartCount_le_publicWord_sq input
  have hMt : M ≤ 2 * t := by
    change output.val.dartCount + 1 ≤ 2 * t at houtput
    omega
  have hmul : (2 * M + 1) * (3 * M + 3) ≤
      (4 * t + 1) * (6 * t + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  change (encodeDiagonalCurve
      (planarPottsDiagonalRankPolynomial output)).length ≤
        100 * (L + 1) ^ 4 + 2
  have hpow : t ^ 2 = (L + 1) ^ 4 := by
    dsimp [t]
    ring
  rw [← hpow]
  nlinarith

end Undec.Core.Holant.Problem.Potts
