module

public import Undec.Core.Holant.Problem.PlanarThreeColouringHuntMarkedCellFibre
public import Undec.Core.Holant.Problem.NumberedThreeColouringHalfMatrixSchedule
public import Undec.Core.Holant.Problem.PlanarPottsDartExpansionNumeric
public import Undec.Core.Holant.Complexity.Structured.FramedListMap
public import Undec.Core.Holant.Complexity.Structured.Conditional
public import Mathlib.Tactic

/-!
# Source-paid 64/66-dart Hunt cell table inventory

Each lower-triangular request prints exactly one fixed plane map:
Hunt's 64-dart crossover when unmarked, and its 66-dart inequality
variant when marked. The source coordinate and mark stay on the row.
This is a block inventory, before any intercell vertex joins.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellTablesProgram

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Complexity.Structured
open NumberedThreeColouringHalfMatrixSchedule
open Potts

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Rows" => prodBitEncoding NL NL
local notation "Cell" => prodBitEncoding N N
local notation "Mark" => prodBitEncoding Cell boolBitEncoding
local notation "Marks" => listBitEncoding Mark
local notation "MarkRows" => prodBitEncoding Mark Rows
local notation "RowList" => listBitEncoding MarkRows

def huntUnmarkedCellTables : List ℕ × List ℕ :=
  numericPottsTables huntWeakCrossoverInput

def huntMarkedCellTables : List ℕ × List ℕ :=
  numericPottsTables huntMarkedCellInput

theorem huntUnmarkedCellTables_lengths :
    huntUnmarkedCellTables.1.length = 64 ∧
      huntUnmarkedCellTables.2.length = 64 := by
  constructor
  · simp only [huntUnmarkedCellTables,
      numericPottsTables_rotation_length]
    rfl
  · simp only [huntUnmarkedCellTables,
      numericPottsTables_pairing_length]
    rfl

theorem huntMarkedCellTables_lengths :
    huntMarkedCellTables.1.length = 66 ∧
      huntMarkedCellTables.2.length = 66 := by
  constructor
  · simp only [huntMarkedCellTables,
      numericPottsTables_rotation_length]
    rfl
  · simp only [huntMarkedCellTables,
      numericPottsTables_pairing_length]
    rfl

def huntCellCode (marked : Bool) : Undec.Core.Holant.Source.MapCode :=
  if marked then huntMarkedCellCode else huntWeakCrossoverCode

def huntCellDartCount (marked : Bool) : ℕ :=
  if marked then 66 else 64

theorem huntCellCode_dartCount (marked : Bool) :
    (huntCellCode marked).dartCount = huntCellDartCount marked := by
  cases marked <;> rfl

def huntCellTables (marked : Bool) : List ℕ × List ℕ :=
  if marked then huntMarkedCellTables else huntUnmarkedCellTables

theorem huntCellTables_lengths (marked : Bool) :
    (huntCellTables marked).1.length = huntCellDartCount marked ∧
      (huntCellTables marked).2.length = huntCellDartCount marked := by
  cases marked
  · exact huntUnmarkedCellTables_lengths
  · exact huntMarkedCellTables_lengths

def huntCellTableRows
    (requests : List ((ℕ × ℕ) × Bool)) :
    List (((ℕ × ℕ) × Bool) × (List ℕ × List ℕ)) :=
  requests.map fun request => (request, huntCellTables request.2)

private noncomputable def selectHuntTablesProgram :
    Program ((ℕ × ℕ) × Bool) (List ℕ × List ℕ)
      Mark Rows := by
  let marked := projectSecond Cell boolBitEncoding
  let yes := constant Mark Rows huntMarkedCellTables
  let no := constant Mark Rows huntUnmarkedCellTables
  exact (selectByBool Rows).comp (marked.fanout (yes.fanout no))

private noncomputable def huntCellTableRowProgram :
    Program ((ℕ × ℕ) × Bool)
      (((ℕ × ℕ) × Bool) × (List ℕ × List ℕ))
      Mark MarkRows :=
  (Program.identity Mark).fanout selectHuntTablesProgram

@[no_expose] noncomputable def huntCellTableRowsProgram :
    Program (List ((ℕ × ℕ) × Bool))
      (List (((ℕ × ℕ) × Bool) × (List ℕ × List ℕ)))
      Marks RowList :=
  mapFramedList huntCellTableRowProgram

@[simp] theorem huntCellTableRowsProgram_run
    (requests : List ((ℕ × ℕ) × Bool)) :
    huntCellTableRowsProgram.run requests =
      huntCellTableRows requests := by
  simp [huntCellTableRowsProgram, huntCellTableRows,
    huntCellTableRowProgram, selectHuntTablesProgram,
    huntCellTables]

noncomputable def graphHuntCellTableRowsProgram :
    Program NumberedThreeColouringGraph
      (List (((ℕ × ℕ) × Bool) × (List ℕ × List ℕ)))
      numberedThreeColouringBitEncoding RowList :=
  huntCellTableRowsProgram.comp graphHalfMatrixScheduleProgram

@[simp] theorem graphHuntCellTableRowsProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphHuntCellTableRowsProgram.run graph =
      huntCellTableRows (graphHalfMatrixScheduleProgram.run graph) := by
  simp [graphHuntCellTableRowsProgram]

theorem graphHuntCellTableRows_polytime :
    Undec.Core.Holant.Complexity.PolytimeComputable
      numberedThreeColouringBitEncoding RowList
      graphHuntCellTableRowsProgram.run :=
  graphHuntCellTableRowsProgram.polytime

theorem graphHuntCellTableRows_outputSize :
    Undec.Core.Holant.Complexity.PolynomialOutputSize
      numberedThreeColouringBitEncoding RowList
      graphHuntCellTableRowsProgram.run :=
  graphHuntCellTableRowsProgram.outputSize

theorem huntCellTableRows_length
    (requests : List ((ℕ × ℕ) × Bool)) :
    (huntCellTableRows requests).length = requests.length := by
  simp [huntCellTableRows]

def huntCellPrintedDarts
    (requests : List ((ℕ × ℕ) × Bool)) : ℕ :=
  (requests.map fun request => huntCellDartCount request.2).sum

theorem huntCellPrintedDarts_le
    (requests : List ((ℕ × ℕ) × Bool)) :
    huntCellPrintedDarts requests ≤ 66 * requests.length := by
  induction requests with
  | nil => simp [huntCellPrintedDarts]
  | cons request rest ih =>
      simp only [huntCellPrintedDarts, List.map_cons,
        List.sum_cons, List.length_cons] at ih ⊢
      cases request.2 <;> simp [huntCellDartCount] at * <;> omega

theorem graphHuntCellPrintedDarts_le_square
    (graph : NumberedThreeColouringGraph) :
    huntCellPrintedDarts
      (graphHalfMatrixScheduleProgram.run graph) ≤
        66 * (graph.vertexCount * graph.vertexCount) := by
  exact (huntCellPrintedDarts_le _).trans
    (Nat.mul_le_mul_left 66
      (graphHalfMatrixSchedule_length_le_square graph))

end Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellTablesProgram
