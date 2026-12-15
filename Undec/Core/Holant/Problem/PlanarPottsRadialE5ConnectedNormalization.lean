module

public import Undec.Core.Holant.Problem.PlanarPottsFullEdgeConnectedRank
public import Undec.Core.Holant.Problem.PlanarPottsRadialE5SamplePrograms

/-!
# Normalization of a connected public E5 coefficient row

The full-edge rank identity required by the costed row normalizer
follows from connectedness of the public planar map. The coefficient
equation is supplied separately.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- On a public planar source, the costed normalizer converts any raw
coefficient row satisfying the stated radial equation to the ordered
diagonal polynomial evaluations. -/
theorem radialE5NormalizeCoefficientRowProgram_correct_connected
    (q : ℕ) (hq : 4 ≤ q)
    (source : PlanarPottsInput) (raw : List ℚ)
    (hraw : raw =
      (List.range (2 * source.val.edgeCount + 1)).map
        (fun predecessor =>
          ((q : ℚ) - 1) ^
            ((predecessor + 1) *
              (source.val.vertexCount -
                planarPottsSubsetGraphicRank source
                  (planarPottsEdgeRepresentatives source.val))) *
            ((planarPottsDiagonalRankPolynomial source).map
              (Int.castRingHom ℚ)).eval
                (radialE5DiagonalNode q (predecessor + 1)))) :
    (radialE5NormalizeCoefficientRowProgram q).run (source, raw) =
      (radialE5DiagonalNodes q source.val.edgeCount).map
        (((planarPottsDiagonalRankPolynomial source).map
          (Int.castRingHom ℚ)).eval) :=
  radialE5NormalizeCoefficientRowProgram_correct q hq source raw
    (planarPottsFullEdge_vertexCount_sub_rank_eq_one source) hraw

end Undec.Core.Holant.Problem
