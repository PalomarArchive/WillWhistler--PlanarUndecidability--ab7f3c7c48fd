module

public import Undec.Core.Holant.Problem.PlanarPottsRadialE5WidthQuerySchedule
public import Undec.Core.Holant.Bridge.PottsE5StretchedChromaticReadout
public import Undec.Core.Holant.Complexity.Structured.FramedListZipDefault

/-!
# Exact stretched radial flow-coefficient row from chromatic answers

The source-paid width schedule is paired with chromatic answer rows
and passed to the fixed-presentation readout. For genuine answers, the
result contains every selected intrinsic flow-support coefficient at
widths `1,...,2N+1`.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.Potts
open Undec.Core.Holant.Complexity.Structured

local notation "P" => pottsInputBitEncoding
local notation "U" => unaryNatBitEncoding
local notation "SourceWidth" => prodBitEncoding P U
local notation "Answers" => listBitEncoding natBitEncoding
local notation "AnswerRows" => listBitEncoding Answers
local notation "Input" => prodBitEncoding P AnswerRows

/-- A polynomial-time TM2 recovers the selected coefficient row from
a physical source map and the ordered nested answer transcript. -/
noncomputable def radialE5StretchedCoefficientRowProgram
    (q : ℕ) (presentation : Presentation q) :
    Program (PlanarPottsInput × List (List ℕ)) (List ℚ)
      Input (listBitEncoding ratBitEncoding) := by
  let source : Program _ PlanarPottsInput Input P :=
    projectFirst P AnswerRows
  let answers : Program _ (List (List ℕ)) Input AnswerRows :=
    projectSecond P AnswerRows
  let widths := radialE5SourceWidthScheduleProgram.comp source
  let paired := (zipFramedListsWithDefault SourceWidth Answers []).comp
    (widths.fanout answers)
  exact (mapFramedList
    (radialE5StretchedChromaticReadoutProgram q presentation)).comp
      paired

theorem radialE5StretchedCoefficientRowProgram_run
    (q : ℕ) (presentation : Presentation q)
    (source : PlanarPottsInput) (answerRows : List (List ℕ)) :
    (radialE5StretchedCoefficientRowProgram q presentation).run
      (source, answerRows) =
      ((zipFramedListsWithDefault SourceWidth Answers []).run
        (radialE5SourceWidthScheduleProgram.run source, answerRows)).map
          (radialE5StretchedChromaticReadoutProgram q presentation).run := by
  simp [radialE5StretchedCoefficientRowProgram, Program.comp_run,
    Program.fanout_run, projectFirst_run, projectSecond_run,
    mapFramedList_run]

/-- At the genuine chromatic transcript, every entry is the intrinsic
flow-support coefficient of its red-subdivided radial map. -/
theorem radialE5StretchedCoefficientRowProgram_correct
    (q : ℕ) (hq : 4 ≤ q) (presentation : Presentation q)
    (source : PlanarPottsInput) :
    (radialE5StretchedCoefficientRowProgram q presentation).run
      (source,
        (radialE5ChromaticWidthQueryScheduleProgram.run source).map
          (fun row => row.map (planarQColouringCount q))) =
      (List.range (2 * source.val.edgeCount + 1)).map
        (fun predecessor =>
          ((flowSupportPolynomial (q : ℤ)
            (planarPottsEdgeRepresentatives
              (radialSourceE5Input source
                (predecessor + 1) (Nat.succ_pos _)).val)
            (planarPottsSubsetGraphicRank
              (radialSourceE5Input source
                (predecessor + 1) (Nat.succ_pos _)))).coeff
              (pottsE5FlowTargetDegree (predecessor + 1)
                source.val.edgeCount) : ℚ)) := by
  let queryRows := radialE5ChromaticWidthQueryScheduleProgram.run source
  let answerRows := queryRows.map
    (fun row => row.map (planarQColouringCount q))
  have hlength :
      (radialE5SourceWidthScheduleProgram.run source).length =
        answerRows.length := by
    simp [radialE5SourceWidthScheduleProgram_run,
      radialE5ChromaticWidthQueryScheduleProgram_run,
      answerRows, queryRows]
  rw [radialE5StretchedCoefficientRowProgram_run,
    zipFramedListsWithDefault_eq_zip_of_length_eq
      SourceWidth Answers []
      (radialE5SourceWidthScheduleProgram.run source)
      answerRows hlength]
  dsimp [answerRows, queryRows]
  rw [radialE5SourceWidthScheduleProgram_run,
    radialE5ChromaticWidthQueryScheduleProgram_run]
  have hzipMap {α β γ : Type} (xs : List α)
      (f : α → β) (g : α → γ) :
      (xs.map f).zip (xs.map g) =
        xs.map (fun x => (f x, g x)) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  rw [List.map_map, hzipMap, List.map_map]
  apply List.map_congr_left
  intro predecessor hpredecessor
  exact radialE5StretchedChromaticReadoutProgram_correct
    q hq presentation source predecessor

end Undec.Core.Holant.Bridge
