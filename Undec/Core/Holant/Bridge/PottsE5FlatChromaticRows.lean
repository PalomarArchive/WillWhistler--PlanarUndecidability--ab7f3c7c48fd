module

public import Undec.Core.Holant.Bridge.PottsE5StretchedCoefficientRow
public import Undec.Core.Holant.Complexity.Structured.FramedListFlatten
public import Undec.Core.Holant.Complexity.Structured.FramedListLength
public import Undec.Core.Holant.Complexity.Structured.FramedListSplitLengths

/-!
# Flat chromatic query and answer rows for E5

The public finite-query interface has one flat ordered query list.
Physical row lengths split the corresponding flat oracle answers back
into width blocks for the stretched coefficient readout.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

set_option maxHeartbeats 1000000

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.Potts
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

local notation "P" => pottsInputBitEncoding
local notation "N" => natBitEncoding
local notation "Answers" => listBitEncoding N
local notation "Input" => prodBitEncoding P Answers

/-- Print the actual nested chromatic queries as a flat ordered row. -/
noncomputable def radialE5FlatChromaticQueryProgram :
    Program PlanarPottsInput (List PlanarPottsInput)
      P (listBitEncoding P) :=
  (flattenFramedList P).comp
    radialE5ChromaticWidthQueryScheduleProgram

@[simp] theorem radialE5FlatChromaticQueryProgram_run
    (source : PlanarPottsInput) :
    radialE5FlatChromaticQueryProgram.run source =
      (radialE5ChromaticWidthQueryScheduleProgram.run source).flatten := by
  simp only [radialE5FlatChromaticQueryProgram,
    Program.comp_run, flattenFramedList_run]

/-- The flat query row is printed in the official list-of-map words
by a standard polynomial-time TM2 machine. -/
theorem radialE5FlatChromaticQueries_public_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      encodePlanarPottsInput
      (encodeList encodePlanarPottsInput)
      radialE5FlatChromaticQueryProgram.run) := by
  have hbitized := TM2OutputSize.comp_polytime_witnesses
    ⟨AlphabetMachine.bitizeOutputWitness
      encodePlanarPottsInput encodePlanarPottsInput_injective⟩
    radialE5FlatChromaticQueryProgram.polytime
  have hpublic := TM2OutputSize.comp_polytime_witnesses
    hbitized
    (framedListToStatementPolynomialTime P
      encodePlanarPottsInput (by intro; rfl))
  simpa only [Function.comp_def, id_eq] using hpublic

/-- Scan the physical query-row length at each width. -/
noncomputable def radialE5QueryRowLengthsProgram :
    Program PlanarPottsInput (List ℕ)
      P (listBitEncoding N) :=
  (mapFramedList (lengthFramedList P)).comp
    radialE5ChromaticWidthQueryScheduleProgram

@[simp] theorem radialE5QueryRowLengthsProgram_run
    (source : PlanarPottsInput) :
    radialE5QueryRowLengthsProgram.run source =
      (radialE5ChromaticWidthQueryScheduleProgram.run source).map
        List.length := by
  simp [radialE5QueryRowLengthsProgram]

/-- Restore the width blocks from a flat chromatic answer transcript. -/
noncomputable def radialE5RegroupChromaticAnswersProgram :
    Program (PlanarPottsInput × List ℕ) (List (List ℕ))
      Input (listBitEncoding Answers) := by
  let source : Program _ PlanarPottsInput Input P :=
    projectFirst P Answers
  let answers : Program _ (List ℕ) Input Answers :=
    projectSecond P Answers
  let lengths := radialE5QueryRowLengthsProgram.comp source
  exact (splitLengthsFramedList N).comp (lengths.fanout answers)

@[simp] theorem radialE5RegroupChromaticAnswersProgram_run
    (source : PlanarPottsInput) (answers : List ℕ) :
    radialE5RegroupChromaticAnswersProgram.run
      (source, answers) =
      ((radialE5ChromaticWidthQueryScheduleProgram.run source).map
        List.length).splitLengths answers := by
  simp [radialE5RegroupChromaticAnswersProgram]

private theorem splitLengths_flatten_map_length
    {α : Type*} (rows : List (List α)) :
    (rows.map List.length).splitLengths rows.flatten = rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
      simp only [List.map_cons, List.flatten_cons,
        List.splitLengths_cons]
      simp [ih]

private theorem splitLengths_flatten_map
    {α β : Type*} (rows : List (List α)) (f : α → β) :
    (rows.map List.length).splitLengths (rows.flatten.map f) =
      rows.map (fun row => row.map f) := by
  rw [List.map_flatten]
  have hlength : rows.map List.length =
      (rows.map (List.map f)).map List.length := by
    simp [List.map_map]
  rw [hlength]
  exact splitLengths_flatten_map_length _

theorem radialE5RegroupChromaticAnswersProgram_genuine
    (q : ℕ) (source : PlanarPottsInput) :
    radialE5RegroupChromaticAnswersProgram.run
      (source,
        (radialE5FlatChromaticQueryProgram.run source).map
          (planarQColouringCount q)) =
      (radialE5ChromaticWidthQueryScheduleProgram.run source).map
        (fun row => row.map (planarQColouringCount q)) := by
  rw [radialE5RegroupChromaticAnswersProgram_run,
    radialE5FlatChromaticQueryProgram_run]
  exact splitLengths_flatten_map _ _

/-- Read every selected intrinsic coefficient from one flat chromatic
answer transcript. -/
noncomputable def radialE5FlatCoefficientRowProgram
    (q : ℕ) (presentation : Presentation q) :
    Program (PlanarPottsInput × List ℕ) (List ℚ)
      Input (listBitEncoding ratBitEncoding) := by
  let source : Program _ PlanarPottsInput Input P :=
    projectFirst P Answers
  let paired := source.fanout radialE5RegroupChromaticAnswersProgram
  exact (radialE5StretchedCoefficientRowProgram q presentation).comp
    paired

theorem radialE5FlatCoefficientRowProgram_run
    (q : ℕ) (presentation : Presentation q)
    (source : PlanarPottsInput) (answers : List ℕ) :
    (radialE5FlatCoefficientRowProgram q presentation).run
      (source, answers) =
      (radialE5StretchedCoefficientRowProgram q presentation).run
        (source,
          radialE5RegroupChromaticAnswersProgram.run
            (source, answers)) := by
  simp only [radialE5FlatCoefficientRowProgram,
    Program.comp_run, Program.fanout_run, projectFirst_run]

theorem radialE5FlatCoefficientRowProgram_correct
    (q : ℕ) (hq : 4 ≤ q) (presentation : Presentation q)
    (source : PlanarPottsInput) :
    (radialE5FlatCoefficientRowProgram q presentation).run
      (source,
        (radialE5FlatChromaticQueryProgram.run source).map
          (planarQColouringCount q)) =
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
  rw [radialE5FlatCoefficientRowProgram_run]
  rw [radialE5RegroupChromaticAnswersProgram_genuine]
  exact radialE5StretchedCoefficientRowProgram_correct
    q hq presentation source

end Undec.Core.Holant.Bridge
