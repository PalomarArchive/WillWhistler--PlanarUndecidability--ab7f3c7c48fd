module

public import Undec.Core.Holant.Bridge.PottsThickeningInterpolation
public import Undec.Core.Holant.Problem.PlanarPottsParallelSampleQueryList
public import Undec.Core.Holant.Statement.RationalScalarRetractionProgram
public import Undec.Core.Holant.Complexity.Structured.RationalAlternatingSum

/-!
# Fixed-field recovery from public parallel sample queries

The actual public map row supplies the Lagrange samples. The exact
presentation prints the distinct nodes, reconstructs coefficients,
retracts their rational coordinates, and evaluates at `-1` with a
standard-TM2 program. No fixed-scalar hardness statement is asserted.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

set_option maxHeartbeats 1000000

open Polynomial
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.Potts
open Undec.Core.Holant.Complexity.Structured

variable {d : ℕ} (P : Presentation d)

/-- The public parallel query row supplies exactly the samples used
by the checked fixed-field Lagrange theorem. -/
theorem pottsThickeningPublicQueries_recover_coefficients
    (q : ℕ) (v : P.K)
    (hy0 : 1 + v ≠ 0)
    (hy : ¬ IsOfFinOrder (1 + v))
    (input : PlanarPottsInput) :
    let nodes := (pottsThickeningNodeProgram P v).run input
    let answers :=
      (parallelSampleQueryListProgram.run input).map
        (planarPottsQPointValue P.K q v)
    P.lagrangeSamplePolynomialProgram.run (nodes, answers) =
      List.ofFn (fun i : Fin nodes.length =>
        (pottsScalarCurvePolynomial (K := P.K) q input).coeff i.val) := by
  let nodes := (pottsThickeningNodeProgram P v).run input
  have hnodes : nodes.length = planarPottsWordSampleCount input := by
    simp [nodes, pottsThickeningNodeProgram_run]
  have hsamples :
      (parallelSampleQueryListProgram.run input).map
          (planarPottsQPointValue P.K q v) =
        List.ofFn (fun i : Fin nodes.length =>
          planarPottsQPointValue P.K q v
            (parallelThickenAllPlanarPottsInput input i.val)) := by
    rw [parallelSampleQueryListProgram_run, List.map_ofFn]
    rw [hnodes]
    rfl
  change P.lagrangeSamplePolynomialProgram.run
    (nodes, (parallelSampleQueryListProgram.run input).map
      (planarPottsQPointValue P.K q v)) = _
  rw [hsamples]
  exact pottsThickeningSamples_recover_coefficients P q v
    hy0 hy input

/-- Costed fixed-field recovery from a public Potts source and the
framed list of point values returned by the sample queries. -/
noncomputable def pottsThickeningPublicRecoveryProgram
    (v : P.K) :
    Program (PlanarPottsInput × List P.K) ℕ
      (prodBitEncoding pottsInputBitEncoding
        (listBitEncoding P.bitEncoding))
      natBitEncoding := by
  let Values := listBitEncoding P.bitEncoding
  let Input := prodBitEncoding pottsInputBitEncoding Values
  let source : Program _ PlanarPottsInput Input
      pottsInputBitEncoding :=
    projectFirst pottsInputBitEncoding Values
  let answers : Program _ (List P.K) Input Values :=
    projectSecond pottsInputBitEncoding Values
  let nodes := (pottsThickeningNodeProgram P v).comp source
  let coefficients := P.lagrangeSamplePolynomialProgram.comp
    (nodes.fanout answers)
  let rationalCoefficients :=
    (mapFramedList P.rationalRetractionProgram).comp coefficients
  exact rationalAlternatingNaturalSum.comp rationalCoefficients

@[simp] theorem pottsThickeningPublicRecoveryProgram_run
    (v : P.K) (input : PlanarPottsInput) (answers : List P.K) :
    (pottsThickeningPublicRecoveryProgram P v).run
      (input, answers) =
        rationalAlternatingNaturalSum.run
          ((P.lagrangeSamplePolynomialProgram.run
            ((pottsThickeningNodeProgram P v).run input,
              answers)).map P.rationalRetractionProgram.run) := by
  simp [pottsThickeningPublicRecoveryProgram]

/-- The signed coefficient list of the `q`-state Potts polynomial
evaluates at `-1` to the exact proper-colouring count. -/
theorem pottsQ_wordCoefficients_eval_neg_one
    (q : ℕ) (input : PlanarPottsInput) :
    ∑ i : Fin (planarPottsWordSampleCount input),
      ((planarPottsQPolynomial q input).coeff i.val : ℤ) *
        (-1 : ℚ) ^ i.val =
          (planarQColouringCount q input : ℚ) := by
  rw [← planarPottsQPointValue_neg_one ℚ q input]
  unfold planarPottsQPointValue
  have hdegree :=
    (planarPottsQPolynomial_natDegree_le q input).trans_lt
      (planarPottsEdgeCount_lt_wordSampleCount input)
  rw [Polynomial.eval₂_eq_sum_range'
    (Int.castRingHom ℚ) hdegree (-1)]
  exact (Fin.sum_univ_eq_sum_range
    (fun i => ((planarPottsQPolynomial q input).coeff i : ℤ) *
      (-1 : ℚ) ^ i) _)

/-- The composed standard-TM2 recovery returns the exact number of
proper `q`-colourings from the actual public parallel query answers.
The non-torsion condition is exactly the distinct-node hypothesis. -/
theorem pottsThickeningPublicRecoveryProgram_correct
    (q : ℕ) (v : P.K)
    (hy0 : 1 + v ≠ 0)
    (hy : ¬ IsOfFinOrder (1 + v))
    (input : PlanarPottsInput) :
    (pottsThickeningPublicRecoveryProgram P v).run
      (input,
        (parallelSampleQueryListProgram.run input).map
          (planarPottsQPointValue P.K q v)) =
      planarQColouringCount q input := by
  let nodes := (pottsThickeningNodeProgram P v).run input
  let curve := pottsScalarCurvePolynomial (K := P.K) q input
  let polynomial := planarPottsQPolynomial q input
  have hnodes : nodes.length = planarPottsWordSampleCount input := by
    simp [nodes, pottsThickeningNodeProgram_run]
  have hcoeff := pottsThickeningPublicQueries_recover_coefficients
    P q v hy0 hy input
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
  rw [pottsThickeningPublicRecoveryProgram_run]
  change rationalAlternatingNaturalSum.run
    ((P.lagrangeSamplePolynomialProgram.run
      (nodes, (parallelSampleQueryListProgram.run input).map
        (planarPottsQPointValue P.K q v))).map
          P.rationalRetractionProgram.run) = _
  rw [hcoeff, hrow, rationalAlternatingNaturalSum_run]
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
