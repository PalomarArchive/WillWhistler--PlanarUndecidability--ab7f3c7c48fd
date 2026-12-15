module

public import Undec.Core.Holant.Bridge.PottsSeriesIntegerCoefficientRowProgram
public import Undec.Core.Holant.Bridge.PottsFlowRowPostProgram
public import Undec.Core.Holant.Problem.PlanarPottsSubsetGraphicRank
public import Undec.Core.Holant.Statement.FieldNaturalCastProgram
public import Undec.Core.Holant.Bridge.PottsZeroWeightPointProgram
public import Undec.Core.Holant.Problem.PlanarPottsDiagonalRankPolynomial

/-!
# Flow coefficient from chromatic series answers

The interpolation row and the signed-binomial postprocessor compose as
standard TM2 programs. The input carries physical vertex-count and
target-degree marker rows. A source-to-marker writer can supply those
rows when this client is used in a graph reduction.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.Potts
open Undec.Core.Holant.Complexity.Structured

local notation "U" => listBitEncoding unitBitEncoding
local notation "Markers" => prodBitEncoding U U

/-- From actual fixed-scalar series oracle answers, recover a selected
flow-support coefficient with source-paid arithmetic. The caller
supplies physical markers for the graph's vertex count and selected
degree. -/
noncomputable def pottsSeriesFlowCoefficientProgram
    {d : ℕ} (P : Presentation d) (q : ℕ) (v : P.K) :
    Program
      ((List Unit × List Unit) ×
        (PlanarPottsInput × List P.K)) ℚ
      (prodBitEncoding Markers
        (prodBitEncoding pottsInputBitEncoding
          (listBitEncoding P.bitEncoding)))
      ratBitEncoding := by
  let Answers := listBitEncoding P.bitEncoding
  let SourceAnswers := prodBitEncoding pottsInputBitEncoding Answers
  let Input := prodBitEncoding Markers SourceAnswers
  let markers : Program _ (List Unit × List Unit) Input Markers :=
    projectFirst Markers SourceAnswers
  let sourceAnswers : Program _ (PlanarPottsInput × List P.K)
      Input SourceAnswers :=
    projectSecond Markers SourceAnswers
  let vertices : Program _ (List Unit) Input U :=
    (projectFirst U U).comp markers
  let degree : Program _ (List Unit) Input U :=
    (projectSecond U U).comp markers
  let row : Program _ (List ℤ) Input
      (listBitEncoding intBitEncoding) :=
    (pottsSeriesTrimmedIntegerCoefficientRowProgram P q v).comp
      sourceAnswers
  exact (fixedQFlowCoefficientProgram q).comp
    (vertices.fanout (degree.fanout row))

@[simp] theorem pottsSeriesFlowCoefficientProgram_run
    {d : ℕ} (P : Presentation d) (q : ℕ) (v : P.K)
    (vertexMarkers degreeMarkers : List Unit)
    (input : PlanarPottsInput) (answers : List P.K) :
    (pottsSeriesFlowCoefficientProgram P q v).run
      ((vertexMarkers, degreeMarkers), (input, answers)) =
      (fixedQFlowCoefficientProgram q).run
        (vertexMarkers,
          (degreeMarkers,
            (pottsSeriesTrimmedIntegerCoefficientRowProgram
              P q v).run (input, answers))) := by
  simp [pottsSeriesFlowCoefficientProgram]

/-- Exact value on the genuine series-query answer row. The marker
lengths are the graph's vertex count and requested degree. -/
theorem pottsSeriesFlowCoefficientProgram_correct
    {d : ℕ} (P : Presentation d) (q : ℕ) (v : P.K)
    (hq : (q : P.K) ≠ 0) (hv : v ≠ 0)
    (hx0 : 1 + (q : P.K) / v ≠ 0)
    (hx : ¬ IsOfFinOrder (1 + (q : P.K) / v))
    (input : PlanarPottsInput) (δ : ℕ) :
    (pottsSeriesFlowCoefficientProgram P q v).run
      ((List.replicate input.val.vertexCount (),
          List.replicate δ ()),
        (input,
          (seriesSampleQueryListProgram.run input).map
            (planarPottsQPointValue P.K q v))) =
      (flowSupportFromPottsRow (q : ℤ) input.val.vertexCount
        (planarPottsEdgeRepresentatives input.val).card
        (fun i => (planarPottsQPolynomial q input).coeff i)).coeff δ := by
  rw [pottsSeriesFlowCoefficientProgram_run,
    pottsSeriesTrimmedIntegerCoefficientRowProgram_correct
      P q v hq hv hx0 hx input]
  exact fixedQFlowCoefficientProgram_correct q
    input.val.vertexCount
    (planarPottsEdgeRepresentatives input.val).card δ
    (fun i => (planarPottsQPolynomial q input).coeff i)

/-- For nonzero `q`, the returned rational equals the integer
flow-support coefficient of the public graph's intrinsic graphic rank. -/
theorem pottsSeriesFlowCoefficientProgram_correct_intrinsic
    {d : ℕ} (P : Presentation d) (q : ℕ) (v : P.K)
    (hqField : (q : P.K) ≠ 0) (hv : v ≠ 0)
    (hx0 : 1 + (q : P.K) / v ≠ 0)
    (hx : ¬ IsOfFinOrder (1 + (q : P.K) / v))
    (hq : q ≠ 0) (input : PlanarPottsInput) (δ : ℕ) :
    (pottsSeriesFlowCoefficientProgram P q v).run
      ((List.replicate input.val.vertexCount (),
          List.replicate δ ()),
        (input,
          (seriesSampleQueryListProgram.run input).map
            (planarPottsQPointValue P.K q v))) =
      ((flowSupportPolynomial (q : ℤ)
        (planarPottsEdgeRepresentatives input.val)
        (planarPottsSubsetGraphicRank input)).coeff δ : ℚ) := by
  rw [pottsSeriesFlowCoefficientProgram_correct
    P q v hqField hv hx0 hx input δ]
  have hpoly :=
    planarPottsQFlowSupport_map_eq_coeffRow_intrinsic
      q hq input
  have hcoeff := congrArg
    (fun p : Polynomial ℚ => p.coeff δ) hpoly
  simpa [Polynomial.coeff_map, Int.castRingHom] using hcoeff.symm

/-- Convert a physical row of natural colouring counts into exact
fixed-field answers before running the same coefficient recovery. -/
noncomputable def pottsChromaticFlowCoefficientProgram
    (q : ℕ) (P : Presentation q) :
    Program
      ((List Unit × List Unit) ×
        (PlanarPottsInput × List ℕ)) ℚ
      (prodBitEncoding Markers
        (prodBitEncoding pottsInputBitEncoding
          (listBitEncoding natBitEncoding)))
      ratBitEncoding := by
  let convert := (mapFramedList P.naturalCastProgram).mapSecond
    pottsInputBitEncoding
  let prepared := (Program.identity Markers).parallel convert
  exact (pottsSeriesFlowCoefficientProgram P q (-1)).comp prepared

@[simp] theorem pottsChromaticFlowCoefficientProgram_run
    (q : ℕ) (P : Presentation q)
    (vertexMarkers degreeMarkers : List Unit)
    (input : PlanarPottsInput) (answers : List ℕ) :
    (pottsChromaticFlowCoefficientProgram q P).run
      ((vertexMarkers, degreeMarkers), (input, answers)) =
      (pottsSeriesFlowCoefficientProgram P q (-1)).run
        ((vertexMarkers, degreeMarkers),
          (input, List.map (fun value : ℕ => (value : P.K)) answers)) := by
  simp only [pottsChromaticFlowCoefficientProgram,
    Program.comp_run, Program.parallel_run, Program.identity_run,
    Program.mapSecond_run, mapFramedList_run]
  rfl

/-- The checked chromatic answer row recovers the public graph's
intrinsic flow-support coefficient for every `q ≥ 4`. -/
theorem pottsChromaticFlowCoefficientProgram_correct
    (q : ℕ) (hq : 4 ≤ q) (P : Presentation q)
    (input : PlanarPottsInput) (δ : ℕ) :
    (pottsChromaticFlowCoefficientProgram q P).run
      ((List.replicate input.val.vertexCount (),
          List.replicate δ ()),
        (input,
          (seriesSampleQueryListProgram.run input).map
            (planarQColouringCount q))) =
      ((flowSupportPolynomial (q : ℤ)
        (planarPottsEdgeRepresentatives input.val)
        (planarPottsSubsetGraphicRank input)).coeff δ : ℚ) := by
  haveI : CharZero P.K :=
    charZero_of_injective_algebraMap (algebraMap ℚ P.K).injective
  rw [pottsChromaticFlowCoefficientProgram_run]
  have hanswers :
      List.map (fun value : ℕ => (value : P.K))
        ((seriesSampleQueryListProgram.run input).map
          (planarQColouringCount q)) =
      (seriesSampleQueryListProgram.run input).map
        (planarPottsQPointValue P.K q (-1)) := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro query _
    exact (planarPottsQPointValue_neg_one P.K q query).symm
  rw [hanswers]
  apply pottsSeriesFlowCoefficientProgram_correct_intrinsic
    P q (-1)
  · exact_mod_cast (show q ≠ 0 by omega)
  · norm_num
  · exact chromatic_first_coordinate_ne_zero hq P
  · exact chromatic_first_coordinate_not_finite hq P
  · omega

/-- Obtain the vertex markers from the public map's canonical
rotation-orbit roots. Only the requested degree markers remain as a
separate physical input row. -/
noncomputable def pottsChromaticFlowCoefficientFromSourceProgram
    (q : ℕ) (P : Presentation q) :
    Program
      (List Unit × (PlanarPottsInput × List ℕ)) ℚ
      (prodBitEncoding U
        (prodBitEncoding pottsInputBitEncoding
          (listBitEncoding natBitEncoding)))
      ratBitEncoding := by
  let Counts := listBitEncoding natBitEncoding
  let SourceAnswers := prodBitEncoding pottsInputBitEncoding Counts
  let Input := prodBitEncoding U SourceAnswers
  let degree : Program _ (List Unit) Input U :=
    projectFirst U SourceAnswers
  let sourceAnswers : Program _ (PlanarPottsInput × List ℕ)
      Input SourceAnswers :=
    projectSecond U SourceAnswers
  let source : Program _ PlanarPottsInput Input
      pottsInputBitEncoding :=
    (projectFirst pottsInputBitEncoding Counts).comp
      sourceAnswers
  let vertices := pottsZeroWeightVertexMarkersProgram.comp source
  exact (pottsChromaticFlowCoefficientProgram q P).comp
    ((vertices.fanout degree).fanout sourceAnswers)

theorem pottsChromaticFlowCoefficientFromSourceProgram_run
    (q : ℕ) (P : Presentation q) (degreeMarkers : List Unit)
    (input : PlanarPottsInput) (answers : List ℕ) :
    (pottsChromaticFlowCoefficientFromSourceProgram q P).run
      (degreeMarkers, (input, answers)) =
    (pottsChromaticFlowCoefficientProgram q P).run
      ((pottsZeroWeightVertexMarkersProgram.run input,
        degreeMarkers), (input, answers)) := by
  simp [pottsChromaticFlowCoefficientFromSourceProgram]

/-- The source-root scanner supplies exactly one unit marker per
public rotation orbit. -/
theorem pottsZeroWeightVertexMarkersProgram_eq_replicate
    (input : PlanarPottsInput) :
    pottsZeroWeightVertexMarkersProgram.run input =
      List.replicate input.val.vertexCount () := by
  have hunit (row : List Unit) :
      row = List.replicate row.length () := by
    induction row with
    | nil => rfl
    | cons head tail ih =>
        cases head
        simpa only [List.length_cons, List.replicate_succ,
          List.cons.injEq, true_and] using ih
  rw [hunit (pottsZeroWeightVertexMarkersProgram.run input),
    pottsZeroWeightVertexMarkersProgram_length,
    planarPottsCanonicalVertexCount_eq_vertexCount]

/-- The source-driven standard TM2 returns the exact intrinsic flow
coefficient on the genuine chromatic series answer row. -/
theorem pottsChromaticFlowCoefficientFromSourceProgram_correct
    (q : ℕ) (hq : 4 ≤ q) (P : Presentation q)
    (input : PlanarPottsInput) (δ : ℕ) :
    (pottsChromaticFlowCoefficientFromSourceProgram q P).run
      (List.replicate δ (),
        (input,
          (seriesSampleQueryListProgram.run input).map
            (planarQColouringCount q))) =
      ((flowSupportPolynomial (q : ℤ)
        (planarPottsEdgeRepresentatives input.val)
        (planarPottsSubsetGraphicRank input)).coeff δ : ℚ) := by
  rw [pottsChromaticFlowCoefficientFromSourceProgram_run,
    pottsZeroWeightVertexMarkersProgram_eq_replicate]
  exact pottsChromaticFlowCoefficientProgram_correct q hq P input δ

end Undec.Core.Holant.Bridge
