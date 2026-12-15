module

public import Undec.Core.Holant.Bridge.PottsSeriesFactorProgram
public import Undec.Core.Holant.Complexity.Structured.FramedListZipDefault
public import Mathlib.Tactic

/-!
# Costed division of public Potts series sample answers

The physical source map prints the factor power row. The returned
field-answer list is paired with it by index; missing factors default
to one on malformed responses. Correctly sized public answer rows
use every exact factor and therefore give the mathematical normalized
interpolation samples.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.Potts
open Undec.Core.Holant.Complexity.Structured

/-- Standard-TM2 exact-field division of a public answer row by the
source-paid per-edge series factor powers. -/
noncomputable def pottsSeriesNormalizeAnswersProgram
    {d : ℕ} (P : Presentation d) (q : ℕ) (v : P.K) :
    Program (PlanarPottsInput × List P.K) (List P.K)
      (prodBitEncoding pottsInputBitEncoding
        (listBitEncoding P.bitEncoding))
      (listBitEncoding P.bitEncoding) := by
  let V := listBitEncoding P.bitEncoding
  let Input := prodBitEncoding pottsInputBitEncoding V
  let source : Program _ PlanarPottsInput Input
      pottsInputBitEncoding :=
    projectFirst pottsInputBitEncoding V
  let answers : Program _ (List P.K) Input V :=
    projectSecond pottsInputBitEncoding V
  let factors := (pottsSeriesFactorPowerProgram P
    (q : P.K) v).comp source
  let paired := (zipFramedListsWithDefault
    P.bitEncoding P.bitEncoding 1).comp
      (answers.fanout factors)
  exact (mapFramedList P.divisionProgram).comp paired

@[simp] theorem pottsSeriesNormalizeAnswersProgram_run
    {d : ℕ} (P : Presentation d) (q : ℕ) (v : P.K)
    (input : PlanarPottsInput) (answers : List P.K) :
    (pottsSeriesNormalizeAnswersProgram P q v).run
      (input, answers) =
        answers.mapIdx (fun index answer =>
          answer /
            ((pottsSeriesFactorPowerProgram P
              (q : P.K) v).run input)[index]?.getD 1) := by
  change ((zipFramedListsWithDefault
    P.bitEncoding P.bitEncoding 1).run
      (answers, (pottsSeriesFactorPowerProgram P
        (q : P.K) v).run input)).map
          P.divisionProgram.run = _
  rw [zipFramedListsWithDefault_run]
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    simp only [List.getElem_map, List.getElem_mapIdx,
      P.divisionProgram_run]

private theorem mapIdx_div_ofFn
    {K : Type*} [Field K] (answers : List K) (n : ℕ)
    (hlength : answers.length = n) (factor : Fin n → K) :
    answers.mapIdx (fun index answer =>
      answer / (List.ofFn factor)[index]?.getD 1) =
      List.ofFn (fun i : Fin n =>
        answers[i.val]?.getD 0 / factor i) := by
  apply List.ext_getElem
  · simpa only [List.length_mapIdx, List.length_ofFn] using hlength
  · intro index hleft hright
    have hanswer : index < answers.length := by
      simpa only [List.length_mapIdx] using hleft
    have hi : index < n := hlength ▸ hanswer
    have hfactor : index < (List.ofFn factor).length := by
      simpa only [List.length_ofFn] using hi
    simp only [List.getElem_mapIdx, List.getElem_ofFn,
      List.getElem?_eq_getElem hanswer,
      List.getElem?_eq_getElem hfactor]
    rfl

/-- On the exact public query row, every answer is divided by its
matching source-paid factor power. No default is used. -/
theorem pottsSeriesNormalizeAnswersProgram_public_run
    {d : ℕ} (P : Presentation d) (q : ℕ) (v : P.K)
    (input : PlanarPottsInput) :
    (pottsSeriesNormalizeAnswersProgram P q v).run
      (input,
        (seriesSampleQueryListProgram.run input).map
          (planarPottsQPointValue P.K q v)) =
      List.ofFn (fun i : Fin (planarPottsWordSampleCount input) =>
        ((seriesSampleQueryListProgram.run input).map
          (planarPottsQPointValue P.K q v))[i.val]?.getD 0 /
          (pottsScalarSeriesFactor (q : P.K) v (i.val + 1)) ^
            (planarPottsSortedEdgeRepresentatives input.val).length) := by
  classical
  let answers :=
    (seriesSampleQueryListProgram.run input).map
      (planarPottsQPointValue P.K q v)
  have hlength : answers.length =
      planarPottsWordSampleCount input := by
    simp [answers, seriesSampleQueryListProgram_run]
  rw [pottsSeriesNormalizeAnswersProgram_run,
    pottsSeriesFactorPowerProgram_run]
  exact mapIdx_div_ofFn answers
    (planarPottsWordSampleCount input) hlength
      (fun i =>
        (pottsScalarSeriesFactor (q : P.K) v (i.val + 1)) ^
          (planarPottsSortedEdgeRepresentatives input.val).length)

/-- The same normalization row indexed by the physical node-list
length, so it feeds the Lagrange machine without a cast of `Fin`. -/
theorem pottsSeriesNormalizeAnswersProgram_public_run_nodes
    {d : ℕ} (P : Presentation d) (q : ℕ) (v : P.K)
    (input : PlanarPottsInput) :
    let nodes := (pottsSeriesNodeProgram P (q : P.K) v).run input
    (pottsSeriesNormalizeAnswersProgram P q v).run
      (input,
        (seriesSampleQueryListProgram.run input).map
          (planarPottsQPointValue P.K q v)) =
      List.ofFn (fun i : Fin nodes.length =>
        ((seriesSampleQueryListProgram.run input).map
          (planarPottsQPointValue P.K q v))[i.val]?.getD 0 /
          (pottsScalarSeriesFactor (q : P.K) v (i.val + 1)) ^
            (planarPottsSortedEdgeRepresentatives input.val).length) := by
  dsimp only
  rw [pottsSeriesNodeProgram_run, List.length_ofFn]
  exact pottsSeriesNormalizeAnswersProgram_public_run P q v input

end Undec.Core.Holant.Bridge
