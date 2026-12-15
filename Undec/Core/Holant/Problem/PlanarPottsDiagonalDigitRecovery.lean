module

public import Undec.Core.Holant.Problem.FiniteMultigraphSeriesDiagonalSubset

/-!
# Recovering diagonal rank digits from the public series output

The public all-edge series writer supplies the exact rank-sum identity.
If the number of inserted vertices per edge exceeds twice the original
edge count, monic polynomial division by the geometric base recovers
every original rank digit. This is an exact algebraic theorem; the
costed oracle query and serializer are separate work.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Polynomial
open Undec.Core.Holant.Core
open EdgeOccurrenceGraph

theorem tutteDiagonalRankDigitListFrom_getElem?
    {E : Type*} [Fintype E]
    (rank : Finset E → ℕ) (fullRank : ℕ) :
    ∀ (count offset index : ℕ), index < count →
      (tutteDiagonalRankDigitListFrom rank fullRank offset count)[index]? =
        some (tutteDiagonalRankDigit rank fullRank (offset + index)) := by
  intro count
  induction count with
  | zero =>
      intro offset index hindex
      omega
  | succ count ih =>
      intro offset index hindex
      cases index with
      | zero =>
          simp [tutteDiagonalRankDigitListFrom]
      | succ index =>
          have htail : index < count := by omega
          simpa [tutteDiagonalRankDigitListFrom,
            Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            ih (offset + 1) index htail

/-- The public diagonal series polynomial determines the complete
rank-digit list when `k > 2m`, with `m` the number of original named
edge occurrences. Loops and parallel edges are included. -/
theorem planarPottsDiagonal_seriesOutput_recover_rankDigits
    (input : PlanarPottsInput) (k : ℕ)
    (hk : 2 * (planarPottsSortedEdgeRepresentatives input.val).length < k) :
    monicPolynomialDigits (diagonalSeriesBase k)
        ((planarPottsSortedEdgeRepresentatives input.val).length + 1)
        (planarPottsDiagonalRankPolynomial
          (seriesSubdivideAllPlanarPottsInput input k)) =
      tutteDiagonalRankDigitListFrom
        (planarPottsSortedOccurrenceGraph input).graphicRank
        ((planarPottsSortedOccurrenceGraph input).graphicRank Finset.univ)
        0 ((planarPottsSortedEdgeRepresentatives input.val).length + 1) := by
  classical
  let graph := planarPottsSortedOccurrenceGraph input
  have hcard : Fintype.card
      (Fin (planarPottsSortedEdgeRepresentatives input.val).length) =
      (planarPottsSortedEdgeRepresentatives input.val).length := by
    simp
  have hfull : graph.graphicRank Finset.univ ≤
      (planarPottsSortedEdgeRepresentatives input.val).length := by
    simpa [graph] using graph.graphicRank_le_selectedCard Finset.univ
  have hbase : 2 * (planarPottsSortedEdgeRepresentatives input.val).length <
      (diagonalSeriesBase k).natDegree := by
    simpa [diagonalSeriesBase_natDegree] using hk
  simpa only [hcard, graph] using
    stretchedDiagonal_recover_rankDigits_of_subsetIdentity
    graph.graphicRank (graph.graphicRank Finset.univ)
    (by simpa [hcard] using hfull)
    (diagonalSeriesBase k)
    (planarPottsDiagonalRankPolynomial
      (seriesSubdivideAllPlanarPottsInput input k))
    (diagonalSeriesBase_monic k)
    (by simpa [hcard] using hbase)
    (by simpa [graph] using
      planarPottsDiagonalRankPolynomial_seriesOutput_eq_rankSum input k)

/-- Any specified recovered digit is precisely the rank digit for
that original-edge subset size. -/
theorem planarPottsDiagonal_seriesOutput_rankDigit_get?
    (input : PlanarPottsInput) (k index : ℕ)
    (hk : 2 * (planarPottsSortedEdgeRepresentatives input.val).length < k)
    (hindex : index ≤
      (planarPottsSortedEdgeRepresentatives input.val).length) :
    (monicPolynomialDigits (diagonalSeriesBase k)
      ((planarPottsSortedEdgeRepresentatives input.val).length + 1)
      (planarPottsDiagonalRankPolynomial
        (seriesSubdivideAllPlanarPottsInput input k)))[index]? =
      some (tutteDiagonalRankDigit
        (planarPottsSortedOccurrenceGraph input).graphicRank
        ((planarPottsSortedOccurrenceGraph input).graphicRank Finset.univ)
        index) := by
  rw [planarPottsDiagonal_seriesOutput_recover_rankDigits input k hk]
  simpa using tutteDiagonalRankDigitListFrom_getElem?
    (planarPottsSortedOccurrenceGraph input).graphicRank
    ((planarPottsSortedOccurrenceGraph input).graphicRank Finset.univ)
    ((planarPottsSortedEdgeRepresentatives input.val).length + 1)
    0 index (by omega)

/-- Shifting a recovered digit by `t = 1 + s` yields the exact
size/rank coefficient count for the original named edge occurrences. -/
theorem planarPottsDiagonal_seriesOutput_recovered_coeff
    (input : PlanarPottsInput) (k index exponent : ℕ)
    (hk : 2 * (planarPottsSortedEdgeRepresentatives input.val).length < k)
    (hindex : index ≤
      (planarPottsSortedEdgeRepresentatives input.val).length) :
    ∃ digit : Polynomial ℤ,
      (monicPolynomialDigits (diagonalSeriesBase k)
        ((planarPottsSortedEdgeRepresentatives input.val).length + 1)
        (planarPottsDiagonalRankPolynomial
          (seriesSubdivideAllPlanarPottsInput input k)))[index]? =
          some digit ∧
      (digit.comp (X + C 1)).coeff exponent =
        ∑ selected : Finset
            (Fin (planarPottsSortedEdgeRepresentatives input.val).length),
          if (planarPottsSortedEdgeRepresentatives input.val).length -
              selected.card = index ∧
              (planarPottsSortedOccurrenceGraph input).graphicRank
                Finset.univ + selected.card -
                2 * (planarPottsSortedOccurrenceGraph input).graphicRank
                  selected = exponent then
            (1 : ℤ) else 0 := by
  refine ⟨tutteDiagonalRankDigit
    (planarPottsSortedOccurrenceGraph input).graphicRank
    ((planarPottsSortedOccurrenceGraph input).graphicRank Finset.univ)
    index, planarPottsDiagonal_seriesOutput_rankDigit_get?
      input k index hk hindex, ?_⟩
  simpa using tutteDiagonalRankDigit_shift_coeff
    (planarPottsSortedOccurrenceGraph input).graphicRank
    ((planarPottsSortedOccurrenceGraph input).graphicRank Finset.univ)
    index exponent

end Undec.Core.Holant.Problem
