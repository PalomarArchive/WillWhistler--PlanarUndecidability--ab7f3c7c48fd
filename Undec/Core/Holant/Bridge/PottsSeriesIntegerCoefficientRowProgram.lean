module

public import Undec.Core.Holant.Bridge.PottsSeriesPublicRecoveryProgram
public import Undec.Core.Holant.Bridge.PottsChromaticSeriesParameters
public import Undec.Core.Holant.Complexity.Structured.RawRational
public import Mathlib.Tactic

/-!
# Integer Potts coefficient row from series queries

The public series query program already prints the source-paid sample
row. This module retains the interpolated coefficient row instead of
evaluating it at a fixed point. The exact field retraction and the
canonical rational numerator recover integer coefficients on the
actual query answers.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open scoped Classical
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.Potts
open Undec.Core.Holant.Complexity.Structured

/-- The numerator field of the canonical rational word is a physical
projection. It agrees with integer inclusion. -/
noncomputable def rationalNumeratorProgram :
    Program ℚ ℤ ratBitEncoding intBitEncoding :=
  (projectFirst intBitEncoding natBitEncoding).comp
    rationalPartsProgram

@[simp] theorem rationalNumeratorProgram_run (value : ℚ) :
    rationalNumeratorProgram.run value = value.num := by
  simp [rationalNumeratorProgram]

/-- Recover the complete signed coefficient row from the same public
series-query answers used by the fixed-point colouring reduction. -/
noncomputable def pottsSeriesIntegerCoefficientRowProgram
    {d : ℕ} (P : Presentation d) (q : ℕ) (v : P.K) :
    Program (PlanarPottsInput × List P.K) (List ℤ)
      (prodBitEncoding pottsInputBitEncoding
        (listBitEncoding P.bitEncoding))
      (listBitEncoding intBitEncoding) := by
  let Values := listBitEncoding P.bitEncoding
  let Input := prodBitEncoding pottsInputBitEncoding Values
  let source : Program _ PlanarPottsInput Input
      pottsInputBitEncoding :=
    projectFirst pottsInputBitEncoding Values
  let nodes := (pottsSeriesNodeProgram P (q : P.K) v).comp source
  let normalized := pottsSeriesNormalizeAnswersProgram P q v
  let coefficients := P.lagrangeSamplePolynomialProgram.comp
    (nodes.fanout normalized)
  let rationalCoefficients :=
    (mapFramedList P.rationalRetractionProgram).comp coefficients
  exact (mapFramedList rationalNumeratorProgram).comp
    rationalCoefficients

@[simp] theorem pottsSeriesIntegerCoefficientRowProgram_run
    {d : ℕ} (P : Presentation d) (q : ℕ) (v : P.K)
    (input : PlanarPottsInput) (answers : List P.K) :
    (pottsSeriesIntegerCoefficientRowProgram P q v).run
      (input, answers) =
        ((P.lagrangeSamplePolynomialProgram.run
          ((pottsSeriesNodeProgram P (q : P.K) v).run input,
            (pottsSeriesNormalizeAnswersProgram P q v).run
              (input, answers))).map
                P.rationalRetractionProgram.run).map
                  Rat.num := by
  simp [pottsSeriesIntegerCoefficientRowProgram]

/-- Actual series answers recover the complete integer coefficient
row of the original Potts polynomial, including loops and parallel
edge occurrences. -/
theorem pottsSeriesIntegerCoefficientRowProgram_correct
    {d : ℕ} (P : Presentation d) (q : ℕ) (v : P.K)
    (hq : (q : P.K) ≠ 0) (hv : v ≠ 0)
    (hx0 : 1 + (q : P.K) / v ≠ 0)
    (hx : ¬ IsOfFinOrder (1 + (q : P.K) / v))
    (input : PlanarPottsInput) :
    (pottsSeriesIntegerCoefficientRowProgram P q v).run
      (input,
        (seriesSampleQueryListProgram.run input).map
          (planarPottsQPointValue P.K q v)) =
      List.ofFn (fun i : Fin (planarPottsWordSampleCount input) =>
        (planarPottsQPolynomial q input).coeff i.val) := by
  let nodes := (pottsSeriesNodeProgram P (q : P.K) v).run input
  let curve := pottsScalarCurvePolynomial (K := P.K) q input
  let polynomial := planarPottsQPolynomial q input
  have hnodes : nodes.length = planarPottsWordSampleCount input := by
    simp [nodes, pottsSeriesNodeProgram_run]
  have hcoeff := pottsSeriesPublicQueries_recover_coefficients
    P q v hq hv hx0 hx input
  dsimp only at hcoeff
  have hcurveCoeff (i : ℕ) :
      curve.coeff i =
        (algebraMap ℚ P.K) ((polynomial.coeff i : ℤ) : ℚ) := by
    simp [curve, polynomial, pottsScalarCurvePolynomial]
  have hcoeff' :
      P.lagrangeSamplePolynomialProgram.run
        (nodes,
          (pottsSeriesNormalizeAnswersProgram P q v).run
            (input,
              (seriesSampleQueryListProgram.run input).map
                (planarPottsQPointValue P.K q v))) =
        List.ofFn (fun i : Fin nodes.length => curve.coeff i.val) := by
    rw [pottsSeriesNormalizeAnswersProgram_public_run_nodes]
    exact hcoeff
  rw [pottsSeriesIntegerCoefficientRowProgram_run, hcoeff']
  simp only [List.map_ofFn]
  rw [← hnodes]
  congr 1
  funext i
  change (P.rationalRetractionProgram.run
    (curve.coeff i.val)).num = polynomial.coeff i.val
  rw [hcurveCoeff,
    P.rationalRetractionProgram_algebraMap]
  simp

/-- At the chromatic point, the nonzero and node-separation
conditions follow from the fixed integer `q ≥ 4`. -/
theorem pottsChromaticSeriesIntegerCoefficientRowProgram_correct
    (q : ℕ) (hq : 4 ≤ q) (P : Presentation q)
    (input : PlanarPottsInput) :
    (pottsSeriesIntegerCoefficientRowProgram P q (-1)).run
      (input,
        (seriesSampleQueryListProgram.run input).map
          (planarPottsQPointValue P.K q (-1))) =
      List.ofFn (fun i : Fin (planarPottsWordSampleCount input) =>
        (planarPottsQPolynomial q input).coeff i.val) := by
  haveI : CharZero P.K :=
    charZero_of_injective_algebraMap (algebraMap ℚ P.K).injective
  apply pottsSeriesIntegerCoefficientRowProgram_correct P q (-1)
  · exact_mod_cast (show q ≠ 0 by omega)
  · norm_num
  · exact chromatic_first_coordinate_ne_zero hq P
  · exact chromatic_first_coordinate_not_finite hq P

/-- The interpolation schedule has one sample per public word bit,
which may exceed the Potts degree. Trim the padded coefficient row at
one more than the number of physical edge representatives. -/
noncomputable def pottsSeriesTrimmedIntegerCoefficientRowProgram
    {d : ℕ} (P : Presentation d) (q : ℕ) (v : P.K) :
    Program (PlanarPottsInput × List P.K) (List ℤ)
      (prodBitEncoding pottsInputBitEncoding
        (listBitEncoding P.bitEncoding))
      (listBitEncoding intBitEncoding) := by
  let Values := listBitEncoding P.bitEncoding
  let Input := prodBitEncoding pottsInputBitEncoding Values
  let source : Program _ PlanarPottsInput Input
      pottsInputBitEncoding :=
    projectFirst pottsInputBitEncoding Values
  let markers := pottsSourceEdgeMarkersProgram.comp source
  let edgeCount := (lengthFramedList unitBitEncoding).comp markers
  let count := successor.comp edgeCount
  let row := pottsSeriesIntegerCoefficientRowProgram P q v
  exact (takeFramedList intBitEncoding).comp (count.fanout row)

@[simp] theorem pottsSeriesTrimmedIntegerCoefficientRowProgram_run
    {d : ℕ} (P : Presentation d) (q : ℕ) (v : P.K)
    (input : PlanarPottsInput) (answers : List P.K) :
    (pottsSeriesTrimmedIntegerCoefficientRowProgram P q v).run
      (input, answers) =
        ((pottsSeriesIntegerCoefficientRowProgram P q v).run
          (input, answers)).take
            ((planarPottsEdgeRepresentatives input.val).card + 1) := by
  simp [pottsSeriesTrimmedIntegerCoefficientRowProgram,
    pottsSourceEdgeMarkersProgram_run,
    planarPottsSortedEdgeRepresentatives_length]

theorem pottsSeriesTrimmedIntegerCoefficientRowProgram_correct
    {d : ℕ} (P : Presentation d) (q : ℕ) (v : P.K)
    (hq : (q : P.K) ≠ 0) (hv : v ≠ 0)
    (hx0 : 1 + (q : P.K) / v ≠ 0)
    (hx : ¬ IsOfFinOrder (1 + (q : P.K) / v))
    (input : PlanarPottsInput) :
    (pottsSeriesTrimmedIntegerCoefficientRowProgram P q v).run
      (input,
        (seriesSampleQueryListProgram.run input).map
          (planarPottsQPointValue P.K q v)) =
      List.ofFn (fun i : Fin
        ((planarPottsEdgeRepresentatives input.val).card + 1) =>
          (planarPottsQPolynomial q input).coeff i.val) := by
  rw [pottsSeriesTrimmedIntegerCoefficientRowProgram_run,
    pottsSeriesIntegerCoefficientRowProgram_correct P q v
      hq hv hx0 hx input]
  let m := (planarPottsEdgeRepresentatives input.val).card
  have hcount : m + 1 ≤ planarPottsWordSampleCount input :=
    Nat.succ_le_iff.mpr (planarPottsEdgeCount_lt_wordSampleCount input)
  rw [← Fin.ofFn_take_eq_take_ofFn hcount]
  congr 1

end Undec.Core.Holant.Bridge
