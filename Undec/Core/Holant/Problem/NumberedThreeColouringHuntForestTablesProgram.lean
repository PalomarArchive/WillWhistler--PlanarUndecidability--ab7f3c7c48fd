module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellOffsetsProgram
public import Undec.Core.Holant.Problem.PlanarPottsDisjointSumListProgram
public import Undec.Core.Holant.Complexity.Structured.FramedListMap
public import Mathlib.Tactic

/-!
# Exact numeric table of the disjoint Hunt cell forest

The source-paid inventory is folded into one numbered rotation and
pairing table. Its exact value is the typed disjoint-sum `MapCode`.
This stage still performs no intercell joins.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellTablesProgram

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.Potts
open Undec.Core.Holant.Complexity.Structured
open NumberedThreeColouringHalfMatrixSchedule

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Rows" => prodBitEncoding NL NL
local notation "Cell" => prodBitEncoding N N
local notation "Mark" => prodBitEncoding Cell boolBitEncoding
local notation "Marks" => listBitEncoding Mark
local notation "RowsList" => listBitEncoding Rows

theorem huntCellTableRows_map_tables
    (requests : List ((ℕ × ℕ) × Bool)) :
    (huntCellTableRows requests).map Prod.snd =
      (huntCellBlockCodes requests).map rawPottsTables := by
  simp only [huntCellTableRows, huntCellBlockCodes,
    List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro request _
  cases request.2 <;> rfl

noncomputable def huntCellForestTablesProgram :
    Program (List ((ℕ × ℕ) × Bool))
      (List ℕ × List ℕ) Marks Rows := by
  let rows : Program _ _ Marks RowsList :=
    (mapFramedList (projectSecond Mark Rows)).comp huntCellTableRowsProgram
  let initial : Program _ _ Marks Rows :=
    constant Marks Rows ([], [])
  exact disjointSumListCappedTablesProgram.comp
    (initial.fanout rows)

/-- The printed rows are literally the rotation and pairing tables
of the separate 64/66-dart map blocks in schedule order. -/
theorem huntCellForestTablesProgram_run
    (requests : List ((ℕ × ℕ) × Bool)) :
    huntCellForestTablesProgram.run requests =
      rawPottsTables (huntCellForestCode requests) := by
  simp only [huntCellForestTablesProgram, Program.comp_run, Program.fanout_run,
    constant_run, mapFramedList_run, projectSecond, huntCellTableRowsProgram_run,
    huntCellTableRows_map_tables, huntCellForestCode]
  exact disjointSumListCappedTablesProgram_correct
    huntCellEmptyCode (huntCellBlockCodes requests)

noncomputable def graphHuntCellForestTablesProgram :
    Program NumberedThreeColouringGraph
      (List ℕ × List ℕ)
      numberedThreeColouringBitEncoding Rows :=
  huntCellForestTablesProgram.comp graphHalfMatrixScheduleProgram

@[simp] theorem graphHuntCellForestTablesProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphHuntCellForestTablesProgram.run graph =
      rawPottsTables
        (huntCellForestCode
          (graphHalfMatrixScheduleProgram.run graph)) := by
  rw [graphHuntCellForestTablesProgram,
    Program.comp_run, huntCellForestTablesProgram_run]

theorem graphHuntCellForestTables_polytime :
    Undec.Core.Holant.Complexity.PolytimeComputable
      numberedThreeColouringBitEncoding Rows
      graphHuntCellForestTablesProgram.run :=
  graphHuntCellForestTablesProgram.polytime

theorem graphHuntCellForestTables_outputSize :
    Undec.Core.Holant.Complexity.PolynomialOutputSize
      numberedThreeColouringBitEncoding Rows
      graphHuntCellForestTablesProgram.run :=
  graphHuntCellForestTablesProgram.outputSize

theorem huntCellForestTables_lengths
    (requests : List ((ℕ × ℕ) × Bool)) :
    (huntCellForestTablesProgram.run requests).1.length =
        huntCellPrintedDarts requests ∧
      (huntCellForestTablesProgram.run requests).2.length =
        huntCellPrintedDarts requests := by
  rw [huntCellForestTablesProgram_run]
  constructor <;>
    simp [rawPottsTables, huntCellForestCode_dartCount]

theorem graphHuntCellPrintedDarts_le_sourceSize
    (graph : NumberedThreeColouringGraph) :
    huntCellPrintedDarts
      (graphHalfMatrixScheduleProgram.run graph) ≤
        66 * (graph.encode.length * graph.encode.length) := by
  calc
    _ ≤ 66 * (graph.vertexCount * graph.vertexCount) :=
      graphHuntCellPrintedDarts_le_square graph
    _ ≤ 66 * (graph.encode.length * graph.encode.length) := by
      apply Nat.mul_le_mul_left
      exact Nat.mul_le_mul graph.vertexCount_le_encode_length
        graph.vertexCount_le_encode_length

end Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellTablesProgram
