module

public import Undec.Core.Holant.Problem.PlanarPottsDiagonalFullRankDigit
public import Undec.Core.Holant.Problem.PlanarPottsSeriesPublicWordProgram

/-!
# The public series writer meets the diagonal digit gap

The writer chooses one more subdivision step than the source dart
count. A well-formed pairing has exactly two darts per edge, so this
choice is strictly beyond the `2m` digit-separation threshold. The
full-rank recovery theorem can therefore use the writer's exact map
without a separate gap hypothesis.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Core

/-- The source-paid writer's subdivision count is large enough to
separate every diagonal rank digit. -/
theorem planarPottsSeriesPublicWord_digitGap
    (input : PlanarPottsInput) :
    2 * (planarPottsSortedEdgeRepresentatives input.val).length <
      input.val.dartCount + 1 := by
  rw [planarPottsSortedEdgeRepresentatives_length]
  have hcount :=
    planarPottsEdgeRepresentatives_two_mul_card_eq_dartCount
      input.val input.property.1
  omega

/-- The first digit extracted from the exact map printed by the
public series writer determines the original full graphic rank. -/
theorem planarPottsDiagonal_publicSeries_fullRank_from_firstDigit
    (input : PlanarPottsInput) :
    (planarPottsSortedOccurrenceGraph input).graphicRank Finset.univ =
      (planarPottsSortedEdgeRepresentatives input.val).length -
        ((monicPolynomialDigits
          (diagonalSeriesBase (input.val.dartCount + 1))
          ((planarPottsSortedEdgeRepresentatives input.val).length + 1)
          (planarPottsDiagonalRankPolynomial
            (seriesSubdivideAllPlanarPottsInput input
              (input.val.dartCount + 1))))[0]?.getD 0).natDegree :=
  planarPottsDiagonal_seriesOutput_fullRank_from_firstDigit
    input (input.val.dartCount + 1)
      (planarPottsSeriesPublicWord_digitGap input)

end Undec.Core.Holant.Problem
