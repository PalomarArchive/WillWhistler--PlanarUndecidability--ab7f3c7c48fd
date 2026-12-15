module

public import Undec.Core.Holant.Bridge.PottsSeriesNormalizationProgram
public import Undec.Core.Holant.Bridge.PottsSeriesQueryRecovery
public import Undec.Core.Holant.Bridge.PottsThickeningQueryRecovery
public import Undec.Core.Holant.Statement.RationalScalarRetractionProgram
public import Undec.Core.Holant.Complexity.Structured.RationalAlternatingSum

/-!
# Costed fixed-field recovery from actual public series samples

The complete program computes the source-paid factor powers, divides
the oracle answers, prints the distinct series nodes, interpolates
the Potts coefficient row, retracts integer coefficients through the
fixed exact presentation, and evaluates at `-1`.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

set_option maxHeartbeats 1000000

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.Potts
open Undec.Core.Holant.Complexity.Structured

/-- Standard-TM2 postprocessor for the public fixed-scalar series
query row. -/
noncomputable def pottsSeriesPublicRecoveryProgram
    {d : ℕ} (P : Presentation d) (q : ℕ) (v : P.K) :
    Program (PlanarPottsInput × List P.K) ℕ
      (prodBitEncoding pottsInputBitEncoding
        (listBitEncoding P.bitEncoding))
      natBitEncoding := by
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
  exact rationalAlternatingNaturalSum.comp rationalCoefficients

@[simp] theorem pottsSeriesPublicRecoveryProgram_run
    {d : ℕ} (P : Presentation d) (q : ℕ) (v : P.K)
    (input : PlanarPottsInput) (answers : List P.K) :
    (pottsSeriesPublicRecoveryProgram P q v).run
      (input, answers) =
        rationalAlternatingNaturalSum.run
          ((P.lagrangeSamplePolynomialProgram.run
            ((pottsSeriesNodeProgram P (q : P.K) v).run input,
              (pottsSeriesNormalizeAnswersProgram P q v).run
                (input, answers))).map
                P.rationalRetractionProgram.run) := by
  simp [pottsSeriesPublicRecoveryProgram]

/-- On the actual public series-query answer row, the costed
postprocessor returns the exact number of proper `q`-colourings.
The nonzero and non-torsion hypotheses are the generic series-point
conditions needed for factor division and distinct interpolation
nodes. -/
theorem pottsSeriesPublicRecoveryProgram_correct
    {d : ℕ} (P : Presentation d) (q : ℕ) (v : P.K)
    (hq : (q : P.K) ≠ 0) (hv : v ≠ 0)
    (hx0 : 1 + (q : P.K) / v ≠ 0)
    (hx : ¬ IsOfFinOrder (1 + (q : P.K) / v))
    (input : PlanarPottsInput) :
    (pottsSeriesPublicRecoveryProgram P q v).run
      (input,
        (seriesSampleQueryListProgram.run input).map
          (planarPottsQPointValue P.K q v)) =
      planarQColouringCount q input := by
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
  have hrow :
      (List.ofFn (fun i : Fin nodes.length =>
        curve.coeff i.val)).map P.rationalRetractionProgram.run =
      List.ofFn (fun i : Fin nodes.length =>
        ((polynomial.coeff i.val : ℤ) : ℚ)) := by
    rw [List.map_ofFn]
    congr 1
    funext i
    change P.rationalRetractionProgram.run (curve.coeff i.val) = _
    rw [hcurveCoeff, P.rationalRetractionProgram_algebraMap]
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
  rw [pottsSeriesPublicRecoveryProgram_run,
    hcoeff', hrow, rationalAlternatingNaturalSum_run]
  have hsum := pottsQ_wordCoefficients_eval_neg_one q input
  have hsum' :
      ((List.ofFn (fun i : Fin nodes.length =>
        ((polynomial.coeff i.val : ℤ) : ℚ))).mapIdx
          (fun index value => value * (-1 : ℚ) ^ index)).sum =
        (planarQColouringCount q input : ℚ) := by
    simpa only [List.mapIdx_eq_ofFn, List.get_ofFn,
      List.length_ofFn, Fin.val_cast, List.sum_ofFn, hnodes] using hsum
  rw [hsum']
  simp

end Undec.Core.Holant.Bridge
