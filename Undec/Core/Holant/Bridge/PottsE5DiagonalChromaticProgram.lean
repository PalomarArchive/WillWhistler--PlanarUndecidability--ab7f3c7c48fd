module

public import Undec.Core.Holant.Bridge.PottsE5IntrinsicFiniteQuery
public import Undec.Core.Holant.Problem.PlanarPottsRadialE5DiagonalCoefficientProgram

/-!
# Diagonal coefficients from flat E5 chromatic answers

The source-paid chromatic coefficient program is followed by the
normalization and interpolation program. The radial coefficient
equation remains the explicit premise of exact diagonal recovery.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.Potts
open Undec.Core.Holant.Complexity.Structured

local notation "P" => pottsInputBitEncoding
local notation "N" => listBitEncoding natBitEncoding
local notation "Q" => listBitEncoding ratBitEncoding
local notation "Input" => prodBitEncoding P N

noncomputable def radialE5DiagonalChromaticProgram
    (q : ℕ) (presentation : Presentation q) :
    Program (PlanarPottsInput × List ℕ) (List ℚ) Input Q := by
  let source : Program _ PlanarPottsInput Input P :=
    projectFirst P N
  let raw := radialE5FlatCoefficientRowProgram q presentation
  exact (radialE5DiagonalCoefficientProgram q).comp
    (source.fanout raw)

@[simp] theorem radialE5DiagonalChromaticProgram_run
    (q : ℕ) (presentation : Presentation q)
    (source : PlanarPottsInput) (answers : List ℕ) :
    (radialE5DiagonalChromaticProgram q presentation).run
      (source, answers) =
      (radialE5DiagonalCoefficientProgram q).run
        (source,
          (radialE5FlatCoefficientRowProgram q presentation).run
            (source, answers)) := by
  simp only [radialE5DiagonalChromaticProgram,
    Program.comp_run, Program.fanout_run,
    projectFirst_run]

/-- If the radial coefficient equation holds on this source, genuine
chromatic answers recover its complete rational diagonal curve. -/
theorem radialE5DiagonalChromaticProgram_correct
    (q : ℕ) (hq : 4 ≤ q) (presentation : Presentation q)
    (source : PlanarPottsInput)
    (hraw : radialE5IntrinsicCoefficientRow q source =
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
    (radialE5DiagonalChromaticProgram q presentation).run
      (source,
        (radialE5FlatChromaticQueryProgram.run source).map
          (planarQColouringCount q)) =
      List.ofFn (fun index :
        Fin (radialE5DiagonalNodes q source.val.edgeCount).length =>
          ((planarPottsDiagonalRankPolynomial source).map
            (Int.castRingHom ℚ)).coeff index.val) := by
  rw [radialE5DiagonalChromaticProgram_run]
  have hflat := radialE5FlatCoefficientRowProgram_correct
    q hq presentation source
  change (radialE5FlatCoefficientRowProgram q presentation).run
      (source,
        (radialE5FlatChromaticQueryProgram.run source).map
          (planarQColouringCount q)) =
      radialE5IntrinsicCoefficientRow q source at hflat
  rw [hflat]
  exact radialE5DiagonalCoefficientProgram_correct
    q hq source _ hraw

end Undec.Core.Holant.Bridge
