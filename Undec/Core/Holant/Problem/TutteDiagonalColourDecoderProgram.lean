module

public import Undec.Core.Holant.Problem.TutteDiagonalColourSignedSumSource
public import Undec.Core.Holant.Problem.TutteDiagonalFullRankProgram
public import Undec.Core.Holant.Problem.PlanarPottsColourSourceCountsProgram
public import Undec.Core.Holant.Bridge.PottsBitizedSourceTablesProgram
public import Undec.Core.Holant.Complexity.Structured.UnaryConversion
public import Undec.Core.Holant.Complexity.Structured.UnaryArithmetic
public import Mathlib.Tactic

/-!
# A complete source-paid decoder for the diagonal Potts curve answer

The input consists of the certified public source plane map and an
ascending integer coefficient vector for the series curve answer.
Every auxiliary field is read by a standard-TM2 program: source
tables, edge and vertex counts, the geometric-base degree, shifted
rank digits, full graphic rank, and the signed chromatic sum. The
fixed-scalar queries producing that curve are a separate reduction.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Potts
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "I" => intBitEncoding
local notation "IL" => listBitEncoding I
local notation "NL" => listBitEncoding N
local notation "Tables" => prodBitEncoding NL NL
local notation "Digits" => listBitEncoding IL
local notation "Input" =>
  prodBitEncoding pottsInputBitEncoding IL

/-- Decode the original three-colouring count from a source and its
public all-edge series-curve coefficient answer. All stages are
ordinary standard-TM2 programs with framed input costs. -/
noncomputable def diagonalColourDecoderProgram :
    Program (PlanarPottsInput × List ℤ) ℤ Input I := by
  let source : Program _ PlanarPottsInput Input pottsInputBitEncoding :=
    projectFirst pottsInputBitEncoding IL
  let answer : Program _ (List ℤ) Input IL :=
    projectSecond pottsInputBitEncoding IL
  let tables : Program _ (List ℕ × List ℕ) Input Tables :=
    pottsBitizedSourceTablesProgram.comp source
  let counts : Program _ (ℕ × ℕ) Input (prodBitEncoding N N) :=
    planarPottsColourSourceCountsProgram.comp source
  let m : Program _ ℕ Input N :=
    (projectFirst N N).comp counts
  let rotation : Program _ (List ℕ) Input NL :=
    (projectFirst NL NL).comp tables
  let k : Program _ ℕ Input N :=
    successor.comp
      (unaryToBinary.comp
        ((framedListLengthUnary N).comp rotation))
  let descending : Program _ (List ℤ) Input IL :=
    (reverseFramedList I).comp answer
  let edgeFrames : Program _ (List ℕ) Input NL :=
    pottsCanonicalEdgeDartsProgram.comp source
  let digitCount : Program _ ℕ Input unaryNatBitEncoding :=
    addUnary.comp
      (((framedListLengthUnary N).comp edgeFrames).fanout
        (constant Input unaryNatBitEncoding 1))
  let vectors : Program _ (List (List ℤ)) Input Digits :=
    diagonalRecoverShiftedDigitsProgram.comp
      ((k.fanout descending).fanout digitCount)
  let fullRank : Program _ ℕ Input N :=
    diagonalFullRankProgram.comp (m.fanout vectors)
  let fields := ((tables.fanout counts).fanout fullRank).fanout vectors
  exact diagonalColourSignedSumProgram.comp fields

@[simp] theorem diagonalColourDecoderProgram_run
    (input : PlanarPottsInput) (answer : List ℤ) :
    diagonalColourDecoderProgram.run (input, answer) =
      let m := (planarPottsSortedEdgeRepresentatives input.val).length
      let V := planarPottsCanonicalVertexCount input
      let vectors := diagonalRecoverShiftedDigitsProgram.run
        ((input.val.dartCount + 1, answer.reverse), m + 1)
      diagonalColourSignedSumProgram.run
        ((((numericPottsTables input, (m, V)),
            diagonalFullRankProgram.run (m, vectors)), vectors)) := by
  simp [diagonalColourDecoderProgram,
    pottsCanonicalEdgeDartsProgram_length,
    planarPottsSortedEdgeRepresentatives_length]

/-- On the exact public series-curve answer, the complete physical
decoder returns the original plane-map three-colouring count. -/
theorem diagonalColourDecoderProgram_source
    (input : PlanarPottsInput) :
    let curve := planarPottsDiagonalRankPolynomial
      (seriesSubdivideAllPlanarPottsInput input
        (input.val.dartCount + 1))
    diagonalColourDecoderProgram.run
      (input, diagonalCurveCoefficients curve) =
        (planarThreeColouringCount input : ℤ) := by
  let curve := planarPottsDiagonalRankPolynomial
    (seriesSubdivideAllPlanarPottsInput input
      (input.val.dartCount + 1))
  let m := (planarPottsSortedEdgeRepresentatives input.val).length
  let vectors := diagonalRecoverShiftedDigitsProgram.run
    ((input.val.dartCount + 1,
      (diagonalCurveCoefficients curve).reverse), m + 1)
  have hrank := planarPottsDiagonal_publicSeries_costedFullRank input
  have hsum := diagonalColourSignedSumProgram_source input
  change diagonalColourDecoderProgram.run
    (input, diagonalCurveCoefficients curve) = _
  rw [diagonalColourDecoderProgram_run]
  change diagonalColourSignedSumProgram.run
    ((((numericPottsTables input,
      (m, planarPottsCanonicalVertexCount input)),
        diagonalFullRankProgram.run (m, vectors)), vectors)) = _
  rw [hrank]
  exact hsum

end Undec.Core.Holant.Problem
