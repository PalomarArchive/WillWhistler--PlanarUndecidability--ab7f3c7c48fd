module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellOffsets
public import Undec.Core.Holant.Complexity.Structured.FramedListSplitAt
public import Undec.Core.Holant.Complexity.Structured.FramedListFilter
public import Undec.Core.Holant.Complexity.Structured.FramedListLength
public import Undec.Core.Holant.Complexity.Structured.FramedListEnumerate
public import Undec.Core.Holant.Complexity.Structured.RetainedWordRow
public import Undec.Core.Holant.Complexity.Structured.NaturalMultiplication
public import Mathlib.Tactic

/-!
# Source-paid variable offsets for the Hunt cell forest

The offset of cell `i` is `64*i + 2*(number of marked cells before i)`.
The program scans the actual prefixProgram, filters its marked requests, and
counts both framed lists. The list program retains the whole source
schedule while visiting its physically numbered entries.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellTablesProgram

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Complexity.Structured
open NumberedThreeColouringHalfMatrixSchedule

local notation "N" => natBitEncoding
local notation "Cell" => prodBitEncoding N N
local notation "Mark" => prodBitEncoding Cell boolBitEncoding
local notation "Marks" => listBitEncoding Mark
local notation "IndexedMark" => prodBitEncoding N Mark
local notation "IndexedMarks" => listBitEncoding IndexedMark
local notation "OffsetInput" => prodBitEncoding N Marks
local notation "RetainedInput" => prodBitEncoding Marks IndexedMark

noncomputable def huntCellBlockOffsetProgram :
    Program (ℕ × List ((ℕ × ℕ) × Bool)) ℕ
      OffsetInput N := by
  let markedRequestPredicate :
      Program ((ℕ × ℕ) × Bool) Bool Mark boolBitEncoding :=
    projectSecond Cell boolBitEncoding
  let prefixProgram : Program _ _ OffsetInput Marks := takeFramedList Mark
  let countPrefix : Program _ _ OffsetInput N :=
    (lengthFramedList Mark).comp prefixProgram
  let countMarked : Program _ _ OffsetInput N :=
    (lengthFramedList Mark).comp
      ((filterFramedList markedRequestPredicate).comp prefixProgram)
  let base : Program _ _ OffsetInput N :=
    multiplication.comp
      ((constant OffsetInput N 64).fanout countPrefix)
  let extra : Program _ _ OffsetInput N :=
    multiplication.comp
      ((constant OffsetInput N 2).fanout countMarked)
  exact (add.comp (base.fanout extra)).transport
    (fun input => huntCellBlockOffset input.2 input.1)
    (by
      rintro ⟨index, requests⟩
      have hformula := huntCellBlockOffset_formula requests index
      have hmark : markedRequestPredicate.run =
          (fun request : (ℕ × ℕ) × Bool => request.2) := rfl
      simpa [base, extra, countPrefix, countMarked,
        prefixProgram, hmark] using hformula.symm)

@[simp] theorem huntCellBlockOffsetProgram_run
    (index : ℕ) (requests : List ((ℕ × ℕ) × Bool)) :
    huntCellBlockOffsetProgram.run (index, requests) =
      huntCellBlockOffset requests index := rfl

private theorem map_mapIdx
    {α β γ : Type*}
    (entries : List α) (f : ℕ → α → β) (g : β → γ) :
    (entries.mapIdx f).map g =
      entries.mapIdx (fun index entry => g (f index entry)) := by
  induction entries generalizing f with
  | nil => rfl
  | cons entry rest ih =>
      simp only [List.mapIdx_cons, List.map_cons]
      exact congrArg (List.cons (g (f 0 entry)))
        (ih (fun index item => f (index + 1) item))

noncomputable def huntCellBlockOffsetsProgram :
    Program (List ((ℕ × ℕ) × Bool)) (List ℕ)
      Marks (listBitEncoding N) := by
  let numbered : Program _ _ Marks IndexedMarks :=
    enumerateFramedList Mark
  let input : Program _ _ Marks
      (prodBitEncoding Marks IndexedMarks) :=
    (Program.identity Marks).fanout numbered
  let huntCellIndexedOffsetProgram : Program _ ℕ RetainedInput N := by
    let retained := projectFirst Marks IndexedMark
    let indexed := projectSecond Marks IndexedMark
    let index := (projectFirst N Mark).comp indexed
    exact huntCellBlockOffsetProgram.comp (index.fanout retained)
  exact ((retainedWordRow huntCellIndexedOffsetProgram).comp input).transport
    (fun requests =>
      requests.mapIdx fun index _ => huntCellBlockOffset requests index)
    (by
      intro requests
      simp [input, numbered, huntCellIndexedOffsetProgram, map_mapIdx])

@[simp] theorem huntCellBlockOffsetsProgram_run
    (requests : List ((ℕ × ℕ) × Bool)) :
    huntCellBlockOffsetsProgram.run requests =
      requests.mapIdx fun index _ =>
        huntCellBlockOffset requests index := rfl

noncomputable def graphHuntCellBlockOffsetsProgram :
    Program NumberedThreeColouringGraph (List ℕ)
      numberedThreeColouringBitEncoding (listBitEncoding N) :=
  huntCellBlockOffsetsProgram.comp graphHalfMatrixScheduleProgram

@[simp] theorem graphHuntCellBlockOffsetsProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphHuntCellBlockOffsetsProgram.run graph =
      (graphHalfMatrixScheduleProgram.run graph).mapIdx
        fun index _ => huntCellBlockOffset
          (graphHalfMatrixScheduleProgram.run graph) index := by
  simp [graphHuntCellBlockOffsetsProgram]

theorem graphHuntCellBlockOffsets_polytime :
    Undec.Core.Holant.Complexity.PolytimeComputable
      numberedThreeColouringBitEncoding (listBitEncoding N)
      graphHuntCellBlockOffsetsProgram.run :=
  graphHuntCellBlockOffsetsProgram.polytime

theorem graphHuntCellBlockOffsets_outputSize :
    Undec.Core.Holant.Complexity.PolynomialOutputSize
      numberedThreeColouringBitEncoding (listBitEncoding N)
      graphHuntCellBlockOffsetsProgram.run :=
  graphHuntCellBlockOffsetsProgram.outputSize

end Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellTablesProgram
