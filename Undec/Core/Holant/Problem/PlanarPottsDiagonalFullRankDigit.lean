module

public import Undec.Core.Holant.Problem.PlanarPottsDiagonalDigitRecovery
public import Mathlib.Tactic

/-!
# Full rank from the first recovered diagonal digit

The curve-oracle decoder receives the source edge count but should not
need a separate graph-rank subroutine. The first monic digit comes only
from the full original edge set and exposes its rank in its degree.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Polynomial
open Undec.Core.Holant.Core

variable {E : Type*} [Fintype E]

theorem tutteDiagonalRankDigit_zero_eq_fullEdgePower
    (rank : Finset E → ℕ) (fullRank : ℕ)
    (hfull : fullRank = rank Finset.univ) :
    tutteDiagonalRankDigit rank fullRank 0 =
      (X - C 1) ^ (Fintype.card E - fullRank) := by
  classical
  have hiff (A : Finset E) :
      Fintype.card E - A.card = 0 ↔ A = Finset.univ := by
    constructor
    · intro h
      apply (Finset.card_eq_iff_eq_univ A).mp
      have hle : A.card ≤ Fintype.card E := Finset.card_le_univ A
      omega
    · intro h
      simp [h]
  have hexp : fullRank + Fintype.card E -
      2 * rank Finset.univ = Fintype.card E - fullRank := by
    rw [← hfull]
    omega
  unfold tutteDiagonalRankDigit
  simp only [hiff]
  simp [hexp]

theorem tutteDiagonalRankDigit_zero_natDegree
    (rank : Finset E → ℕ) (fullRank : ℕ)
    (hfull : fullRank = rank Finset.univ) :
    (tutteDiagonalRankDigit rank fullRank 0).natDegree =
      Fintype.card E - fullRank := by
  rw [tutteDiagonalRankDigit_zero_eq_fullEdgePower rank fullRank hfull]
  rw [(monic_X_sub_C (1 : ℤ)).natDegree_pow,
    natDegree_X_sub_C]
  simp

/-- With the first digit extracted from the *public* series polynomial,
the original full graphic rank equals edge count minus its degree. -/
theorem planarPottsDiagonal_seriesOutput_firstDigit_fullRank
    (input : PlanarPottsInput) (k : ℕ)
    (hk : 2 * (planarPottsSortedEdgeRepresentatives input.val).length < k) :
    let m := (planarPottsSortedEdgeRepresentatives input.val).length
    let digits := monicPolynomialDigits (diagonalSeriesBase k)
      (m + 1)
      (planarPottsDiagonalRankPolynomial
        (seriesSubdivideAllPlanarPottsInput input k))
    (digits[0]?.getD 0).natDegree =
      m - (planarPottsSortedOccurrenceGraph input).graphicRank
        Finset.univ := by
  classical
  dsimp
  rw [planarPottsDiagonal_seriesOutput_rankDigit_get?
    input k 0 hk (by omega)]
  simp only [Option.getD_some]
  simpa using tutteDiagonalRankDigit_zero_natDegree
    (planarPottsSortedOccurrenceGraph input).graphicRank
    ((planarPottsSortedOccurrenceGraph input).graphicRank Finset.univ)
    rfl

theorem planarPottsDiagonal_seriesOutput_fullRank_from_firstDigit
    (input : PlanarPottsInput) (k : ℕ)
    (hk : 2 * (planarPottsSortedEdgeRepresentatives input.val).length < k) :
    (planarPottsSortedOccurrenceGraph input).graphicRank Finset.univ =
      (planarPottsSortedEdgeRepresentatives input.val).length -
        ((monicPolynomialDigits (diagonalSeriesBase k)
          ((planarPottsSortedEdgeRepresentatives input.val).length + 1)
          (planarPottsDiagonalRankPolynomial
            (seriesSubdivideAllPlanarPottsInput input k)))[0]?.getD 0).natDegree := by
  have hdegree := planarPottsDiagonal_seriesOutput_firstDigit_fullRank
    input k hk
  dsimp at hdegree
  have hle :
      (planarPottsSortedOccurrenceGraph input).graphicRank Finset.univ ≤
        (planarPottsSortedEdgeRepresentatives input.val).length := by
    simpa using
      (planarPottsSortedOccurrenceGraph input).graphicRank_le_selectedCard
        Finset.univ
  omega

end Undec.Core.Holant.Problem
