module

public import Undec.Core.Holant.Bridge.PottsSeriesNodeProgram
public import Undec.Core.Holant.Problem.PlanarPottsSeriesSampleQueryList
public import Undec.Core.Holant.Problem.PlanarPottsSeriesScheduleProgram
public import Undec.Core.Holant.Statement.FieldPowerProgram
public import Mathlib.Tactic

/-!
# Source-paid normalization factors for fixed-scalar series samples

The public word's sample frames pay for each path factor. The public
plane map's smaller-dart edge representatives pay for its exponent.
Every factor power is computed in the supplied exact field
presentation by standard-TM2 programs.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.Potts
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "M" => listBitEncoding unitBitEncoding

/-- One physically bounded local path factor. The path length is
clamped to the actual number of sample frames supplied. -/
noncomputable def pottsSeriesFactorAtFramedIndex
    {d : ℕ} (P : Presentation d) (q v : P.K) :
    Program (List ℕ × ℕ) P.K
      (prodBitEncoding NL N) P.bitEncoding := by
  let Input := prodBitEncoding NL N
  let schedule : Program _ (List ℕ) Input NL :=
    projectFirst NL N
  let index : Program _ ℕ Input N :=
    projectSecond NL N
  let firstFrames : Program _ (List ℕ) Input NL :=
    (takeFramedList N).comp
      ((successor.comp index).fanout schedule)
  let markers : Program _ (List Unit) Input M :=
    (mapFramedList (constant N unitBitEncoding ())).comp firstFrames
  let qScalar : Program _ P.K Input P.bitEncoding :=
    constant Input P.bitEncoding q
  let vScalar : Program _ P.K Input P.bitEncoding :=
    constant Input P.bitEncoding v
  let qPlusV : Program _ P.K Input P.bitEncoding :=
    constant Input P.bitEncoding (q + v)
  let wholePower := P.fieldPowerMarkersProgram.comp
    (qPlusV.fanout markers)
  let edgePower := P.fieldPowerMarkersProgram.comp
    (vScalar.fanout markers)
  let delta := P.subtractionProgram.comp
    (wholePower.fanout edgePower)
  exact P.divisionProgram.comp (delta.fanout qScalar)

@[simp] theorem pottsSeriesFactorAtFramedIndex_run
    {d : ℕ} (P : Presentation d) (q v : P.K)
    (schedule : List ℕ) (index : ℕ) :
    (pottsSeriesFactorAtFramedIndex P q v).run
      (schedule, index) =
        pottsScalarSeriesFactor q v
          (min (index + 1) schedule.length) := by
  simp [pottsSeriesFactorAtFramedIndex,
    pottsScalarSeriesFactor]

/-- The exact row of local series factors, printed from the physical
public-word interpolation schedule. -/
noncomputable def pottsSeriesFactorProgram
    {d : ℕ} (P : Presentation d) (q v : P.K) :
    Program PlanarPottsInput (List P.K)
      pottsInputBitEncoding (listBitEncoding P.bitEncoding) :=
  ((retainedWordRow (pottsSeriesFactorAtFramedIndex P q v)).comp
    ((Program.identity NL).fanout (Program.identity NL))).comp
      pottsWordSampleIndices

theorem pottsSeriesFactorProgram_run
    {d : ℕ} (P : Presentation d) (q v : P.K)
    (input : PlanarPottsInput) :
    (pottsSeriesFactorProgram P q v).run input =
      List.ofFn (fun index : Fin (planarPottsWordSampleCount input) =>
        pottsScalarSeriesFactor q v (index.val + 1)) := by
  simp only [pottsSeriesFactorProgram, Program.comp_run,
    Program.fanout_run, Program.identity_run,
    pottsWordSampleIndices_run, retainedWordRow_run]
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    have hindex : index < planarPottsWordSampleCount input := by
      simpa using hleft
    simp [pottsSeriesFactorAtFramedIndex_run,
      List.getElem_map, hindex]

/-- The public map's pairing table supplies exactly one marker for
each original undirected edge occurrence. -/
noncomputable def pottsSourceEdgeMarkersProgram :
    Program PlanarPottsInput (List Unit)
      pottsInputBitEncoding M :=
  (mapFramedList (constant N unitBitEncoding ())).comp
    (seriesRepresentativesProgram.comp
      parallelSourceRowsProgram)

theorem pottsSourceEdgeMarkersProgram_run
    (input : PlanarPottsInput) :
    pottsSourceEdgeMarkersProgram.run input =
      List.replicate
        (planarPottsSortedEdgeRepresentatives input.val).length () := by
  have hrepresentatives :
      seriesRepresentativesProgram.run (numericPottsTables input) =
        (planarPottsSortedEdgeRepresentatives input.val).map Fin.val := by
    have h := seriesRepresentativesProgram_run
      (numericPottsTables input).1 (numericPottsTables input).2
    simpa only [Prod.mk.eta, numericSeriesRepresentatives_correct] using h
  simp [pottsSourceEdgeMarkersProgram,
    parallelSourceRowsProgram_run, hrepresentatives,
    Function.comp_def]

/-- Source-paid field-power row for every local series factor. -/
noncomputable def pottsSeriesFactorPowerProgram
    {d : ℕ} (P : Presentation d) (q v : P.K) :
    Program PlanarPottsInput (List P.K)
      pottsInputBitEncoding (listBitEncoding P.bitEncoding) := by
  let factors := pottsSeriesFactorProgram P q v
  let markers := pottsSourceEdgeMarkersProgram
  let powerClient := P.fieldPowerMarkersProgram.comp
    (swapProduct M P.bitEncoding)
  exact (retainedWordRow powerClient).comp
    (markers.fanout factors)

theorem pottsSeriesFactorPowerProgram_run
    {d : ℕ} (P : Presentation d) (q v : P.K)
    (input : PlanarPottsInput) :
    (pottsSeriesFactorPowerProgram P q v).run input =
      List.ofFn (fun index : Fin (planarPottsWordSampleCount input) =>
        (pottsScalarSeriesFactor q v (index.val + 1)) ^
          (planarPottsSortedEdgeRepresentatives input.val).length) := by
  simp only [pottsSeriesFactorPowerProgram, Program.comp_run,
    Program.fanout_run, retainedWordRow_run,
    pottsSeriesFactorProgram_run,
    pottsSourceEdgeMarkersProgram_run,
    List.map_ofFn]
  congr 1
  funext index
  simp [P.fieldPowerMarkersProgram_run]

end Undec.Core.Holant.Bridge
