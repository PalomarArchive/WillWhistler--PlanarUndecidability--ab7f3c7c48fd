module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHalfMatrixSchedule
public import Undec.Core.Holant.Complexity.Structured.UnaryConversion
public import Undec.Core.Holant.Complexity.Structured.FramedListMap
public import Undec.Core.Holant.Complexity.Structured.RetainedWordRow
public import Mathlib.Tactic

/-!
# Source-paid gluing requests between adjacent half-matrix boxes

The lower-triangular crossing grid has two sorts of shared-side
signal joins: cells in consecutive rows of one column, and cells
in consecutive columns of one row. These are coordinate requests for
later physical gluing. The table here certifies their exact order and
source-paid enumeration; it does not assert any planar map surgery.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringHalfMatrixGlueSchedule

open Undec.Core.Holant.Complexity.Structured
open NumberedThreeColouringHalfMatrixSchedule

local notation "N" => natBitEncoding
local notation "Cell" => prodBitEncoding N N
private abbrev Cells := listBitEncoding Cell
local notation "WithWidth" => prodBitEncoding N Cell
local notation "WithWidths" => listBitEncoding WithWidth
local notation "Join" => prodBitEncoding Cell Cell
local notation "Joins" => listBitEncoding Join
local notation "Triple" => prodBitEncoding Cell Join
local notation "Triples" => listBitEncoding Triple
local notation "Mark" => prodBitEncoding Cell boolBitEncoding
local notation "Marks" => listBitEncoding Mark

/-- One step down a column or rightward along a row. -/
def south (cell : ℕ × ℕ) : ℕ × ℕ :=
  (cell.1 + 1, cell.2)

def east (cell : ℕ × ℕ) : ℕ × ℕ :=
  (cell.1, cell.2 + 1)

private noncomputable def southProgram :
    Program (ℕ × ℕ) (ℕ × ℕ) Cell Cell :=
  ((successor.comp (projectFirst N N)).fanout
    (projectSecond N N)).transport south
      (by rintro ⟨i, j⟩; rfl)

private noncomputable def eastProgram :
    Program (ℕ × ℕ) (ℕ × ℕ) Cell Cell :=
  ((projectFirst N N).fanout
    (successor.comp (projectSecond N N))).transport east
      (by rintro ⟨i, j⟩; rfl)

@[simp] private theorem southProgram_run (cell : ℕ × ℕ) :
    southProgram.run cell = south cell := rfl

@[simp] private theorem eastProgram_run (cell : ℕ × ℕ) :
    eastProgram.run cell = east cell := rfl

/-- Retain the binary version of the physically supplied unary width
with every generated grid cell. -/
noncomputable def cellsWithWidthProgram :
    Program ℕ (List (ℕ × (ℕ × ℕ)))
      unaryNatBitEncoding WithWidths :=
  (retainedWordRow (Program.identity WithWidth)).comp
    (unaryToBinary.fanout halfMatrixCellsProgram)

@[simp] theorem cellsWithWidthProgram_run (n : ℕ) :
    cellsWithWidthProgram.run n =
      (halfMatrixCells n).map fun cell => (n, cell) := by
  simp [cellsWithWidthProgram]

/-- The southern neighbor is a real cell exactly when the next row
is still inside the unary vertex budget. -/
private noncomputable def hasSouthProgram :
    Program (ℕ × (ℕ × ℕ)) Bool WithWidth boolBitEncoding := by
  let width := projectFirst N Cell
  let row := (projectFirst N N).comp (projectSecond N Cell)
  exact lessThan.comp ((successor.comp row).fanout width)

@[simp] private theorem hasSouthProgram_run (n : ℕ) (cell : ℕ × ℕ) :
    hasSouthProgram.run (n, cell) = decide (cell.1 + 1 < n) := by
  rcases cell with ⟨i, j⟩
  simp [hasSouthProgram]

/-- The eastern neighbor is a real cell exactly when the next
column remains strictly below the diagonal. -/
private noncomputable def hasEastProgram :
    Program (ℕ × ℕ) Bool Cell boolBitEncoding :=
  lessThan.comp
    ((successor.comp (projectSecond N N)).fanout
      (projectFirst N N))

@[simp] private theorem hasEastProgram_run (cell : ℕ × ℕ) :
    hasEastProgram.run cell = decide (cell.2 + 1 < cell.1) := by
  rcases cell with ⟨i, j⟩
  simp [hasEastProgram]

private noncomputable def southJoinProgram :
    Program (ℕ × (ℕ × ℕ)) ((ℕ × ℕ) × (ℕ × ℕ))
      WithWidth Join := by
  let cell := projectSecond N Cell
  exact cell.fanout (southProgram.comp cell)

private noncomputable def eastJoinProgram :
    Program (ℕ × ℕ) ((ℕ × ℕ) × (ℕ × ℕ))
      Cell Join :=
  (Program.identity Cell).fanout eastProgram

@[simp] private theorem southJoinProgram_run
    (n : ℕ) (cell : ℕ × ℕ) :
    southJoinProgram.run (n, cell) = (cell, south cell) := by
  simp [southJoinProgram]

@[simp] private theorem eastJoinProgram_run (cell : ℕ × ℕ) :
    eastJoinProgram.run cell = (cell, east cell) := by
  simp [eastJoinProgram]

/-- Strictly valid shared-side requests, in row-major source-cell
order. A cell can contribute one south join and one east join. -/
def southJoins (n : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((halfMatrixCells n).filter fun cell => cell.1 + 1 < n).map
    fun cell => (cell, south cell)

def eastJoins (n : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((halfMatrixCells n).filter fun cell => cell.2 + 1 < cell.1).map
    fun cell => (cell, east cell)

@[no_expose]
noncomputable def southJoinsProgram :
    Program ℕ (List ((ℕ × ℕ) × (ℕ × ℕ)))
      unaryNatBitEncoding Joins :=
  (mapFramedList southJoinProgram).comp
    ((filterFramedList hasSouthProgram).comp
      cellsWithWidthProgram)

@[no_expose]
noncomputable def eastJoinsProgram :
    Program ℕ (List ((ℕ × ℕ) × (ℕ × ℕ)))
      unaryNatBitEncoding Joins :=
  (mapFramedList eastJoinProgram).comp
    ((filterFramedList hasEastProgram).comp
      halfMatrixCellsProgram)

@[simp] theorem southJoinsProgram_run (n : ℕ) :
    southJoinsProgram.run n = southJoins n := by
  have hpred : (fun input : ℕ × (ℕ × ℕ) =>
      hasSouthProgram.run input) =
      (fun input => decide (input.2.1 + 1 < input.1)) := by
    funext ⟨width, cell⟩
    exact hasSouthProgram_run width cell
  simp [southJoinsProgram, southJoins, cellsWithWidthProgram_run,
    List.filter_map, List.map_map, Function.comp_def,
    hpred]

@[simp] theorem eastJoinsProgram_run (n : ℕ) :
    eastJoinsProgram.run n = eastJoins n := by
  have hpred : hasEastProgram.run =
      (fun cell : ℕ × ℕ => decide (cell.2 + 1 < cell.1)) := by
    funext cell
    exact hasEastProgram_run cell
  have hjoin : eastJoinProgram.run =
      (fun cell : ℕ × ℕ => (cell, east cell)) := by
    funext cell
    exact eastJoinProgram_run cell
  simp [eastJoinsProgram, eastJoins, hpred, hjoin]

/-- A south request joins exactly two consecutive boxes in one
column; both boxes are valid lower-triangular cells. -/
theorem southJoins_mem_iff (n i j : ℕ) :
    ((i, j), (i + 1, j)) ∈ southJoins n ↔
      j < i ∧ i + 1 < n := by
  simp [southJoins, south, List.mem_map,
    halfMatrixCells_mem_iff]
  omega

/-- An east request joins exactly two consecutive boxes in one row. -/
theorem eastJoins_mem_iff (n i j : ℕ) :
    ((i, j), (i, j + 1)) ∈ eastJoins n ↔
      j + 1 < i ∧ i < n := by
  simp [eastJoins, east, List.mem_map,
    halfMatrixCells_mem_iff]
  omega

/-- The two request lists inherit the uniqueness and quadratic size
bound of their physical source cells. -/
theorem southJoins_length_le_square (n : ℕ) :
    (southJoins n).length ≤ n * n := by
  have h := List.length_filter_le
    (fun cell : ℕ × ℕ => decide (cell.1 + 1 < n))
    (halfMatrixCells n)
  simp only [southJoins, List.length_map]
  exact h.trans (halfMatrixCells_length_le_square n)

theorem eastJoins_length_le_square (n : ℕ) :
    (eastJoins n).length ≤ n * n := by
  have h := List.length_filter_le
    (fun cell : ℕ × ℕ => decide (cell.2 + 1 < cell.1))
    (halfMatrixCells n)
  simp only [eastJoins, List.length_map]
  exact h.trans (halfMatrixCells_length_le_square n)

/-- A palette-reference duplicator is needed where a box has both
its southern and eastern neighbors. The three requested cells form
the local L-shaped pattern named in Barbanchon's grid. -/
private noncomputable def hasPaletteTripleProgram :
    Program (ℕ × (ℕ × ℕ)) Bool WithWidth boolBitEncoding := by
  let eastFlag := hasEastProgram.comp (projectSecond N Cell)
  let flags := hasSouthProgram.fanout eastFlag
  let both := ofFiniteDomain
    (prodBitEncoding boolBitEncoding boolBitEncoding)
    boolBitEncoding (fun pair : Bool × Bool => pair.1 && pair.2)
  exact both.comp flags

@[simp] private theorem hasPaletteTripleProgram_run
    (n : ℕ) (cell : ℕ × ℕ) :
    hasPaletteTripleProgram.run (n, cell) =
      decide (cell.1 + 1 < n ∧ cell.2 + 1 < cell.1) := by
  rcases cell with ⟨i, j⟩
  simp [hasPaletteTripleProgram]

private noncomputable def paletteTripleProgram :
    Program (ℕ × (ℕ × ℕ))
      ((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)))
      WithWidth Triple := by
  let cell := projectSecond N Cell
  exact cell.fanout
    ((southProgram.comp cell).fanout (eastProgram.comp cell))

@[simp] private theorem paletteTripleProgram_run
    (n : ℕ) (cell : ℕ × ℕ) :
    paletteTripleProgram.run (n, cell) =
      (cell, (south cell, east cell)) := by
  simp [paletteTripleProgram]

def paletteTriples (n : ℕ) :
    List ((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) :=
  ((halfMatrixCells n).filter fun cell =>
    decide (cell.1 + 1 < n ∧ cell.2 + 1 < cell.1)).map
      fun cell => (cell, (south cell, east cell))

@[no_expose]
noncomputable def paletteTriplesProgram :
    Program ℕ
      (List ((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))))
      unaryNatBitEncoding Triples :=
  (mapFramedList paletteTripleProgram).comp
    ((filterFramedList hasPaletteTripleProgram).comp
      cellsWithWidthProgram)

@[simp] theorem paletteTriplesProgram_run (n : ℕ) :
    paletteTriplesProgram.run n = paletteTriples n := by
  have hpred : (fun input : ℕ × (ℕ × ℕ) =>
      hasPaletteTripleProgram.run input) =
      (fun input => decide
        (input.2.1 + 1 < input.1 ∧
         input.2.2 + 1 < input.2.1)) := by
    funext ⟨width, cell⟩
    exact hasPaletteTripleProgram_run width cell
  simp [paletteTriplesProgram, paletteTriples,
    cellsWithWidthProgram_run, List.filter_map,
    List.map_map, Function.comp_def, hpred]

theorem paletteTriples_mem_iff (n i j : ℕ) :
    ((i, j), ((i + 1, j), (i, j + 1))) ∈
      paletteTriples n ↔
      j + 1 < i ∧ i + 1 < n := by
  simp [paletteTriples, south, east,
    List.mem_map, halfMatrixCells_mem_iff]
  omega

theorem paletteTriples_length_le_square (n : ℕ) :
    (paletteTriples n).length ≤ n * n := by
  have h := List.length_filter_le
    (fun cell : ℕ × ℕ =>
      decide (cell.1 + 1 < n ∧ cell.2 + 1 < cell.1))
    (halfMatrixCells n)
  simp only [paletteTriples, List.length_map]
  exact h.trans (halfMatrixCells_length_le_square n)

/-- Boundary junctions have only two neighboring crossing boxes.
The paper's figure includes pair duplicators along these margins;
without them, the interior triples leave some palette references
independent. -/
private noncomputable def paletteSouthBoundaryPredicate :
    Program (ℕ × (ℕ × ℕ)) Bool WithWidth boolBitEncoding := by
  let eastFlag := hasEastProgram.comp (projectSecond N Cell)
  let flags := hasSouthProgram.fanout eastFlag
  let select := ofFiniteDomain
    (prodBitEncoding boolBitEncoding boolBitEncoding)
    boolBitEncoding (fun pair : Bool × Bool => pair.1 && !pair.2)
  exact select.comp flags

@[simp] private theorem paletteSouthBoundaryPredicate_run
    (n : ℕ) (cell : ℕ × ℕ) :
    paletteSouthBoundaryPredicate.run (n, cell) =
      decide (cell.1 + 1 < n ∧ ¬ cell.2 + 1 < cell.1) := by
  rcases cell with ⟨i, j⟩
  simp [paletteSouthBoundaryPredicate]
  by_cases hi : i + 1 < n <;>
    by_cases hj : j + 1 < i <;>
      simp [hi, hj]; omega

private noncomputable def paletteEastBoundaryPredicate :
    Program (ℕ × (ℕ × ℕ)) Bool WithWidth boolBitEncoding := by
  let eastFlag := hasEastProgram.comp (projectSecond N Cell)
  let flags := hasSouthProgram.fanout eastFlag
  let select := ofFiniteDomain
    (prodBitEncoding boolBitEncoding boolBitEncoding)
    boolBitEncoding (fun pair : Bool × Bool => !pair.1 && pair.2)
  exact select.comp flags

@[simp] private theorem paletteEastBoundaryPredicate_run
    (n : ℕ) (cell : ℕ × ℕ) :
    paletteEastBoundaryPredicate.run (n, cell) =
      decide (¬ cell.1 + 1 < n ∧ cell.2 + 1 < cell.1) := by
  rcases cell with ⟨i, j⟩
  simp [paletteEastBoundaryPredicate]
  by_cases hi : i + 1 < n <;>
    by_cases hj : j + 1 < i <;>
      simp [hi, hj]; omega

def paletteSouthBoundaryJoins (n : ℕ) :
    List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((halfMatrixCells n).filter fun cell =>
    decide (cell.1 + 1 < n ∧ ¬ cell.2 + 1 < cell.1)).map
      fun cell => (cell, south cell)

def paletteEastBoundaryJoins (n : ℕ) :
    List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((halfMatrixCells n).filter fun cell =>
    decide (¬ cell.1 + 1 < n ∧ cell.2 + 1 < cell.1)).map
      fun cell => (cell, east cell)

@[no_expose]
noncomputable def paletteSouthBoundaryJoinsProgram :
    Program ℕ (List ((ℕ × ℕ) × (ℕ × ℕ)))
      unaryNatBitEncoding Joins :=
  (mapFramedList southJoinProgram).comp
    ((filterFramedList paletteSouthBoundaryPredicate).comp
      cellsWithWidthProgram)

@[no_expose]
noncomputable def paletteEastBoundaryJoinsProgram :
    Program ℕ (List ((ℕ × ℕ) × (ℕ × ℕ)))
      unaryNatBitEncoding Joins :=
  (mapFramedList
    (eastJoinProgram.comp (projectSecond N Cell))).comp
    ((filterFramedList paletteEastBoundaryPredicate).comp
      cellsWithWidthProgram)

@[simp] theorem paletteSouthBoundaryJoinsProgram_run (n : ℕ) :
    paletteSouthBoundaryJoinsProgram.run n =
      paletteSouthBoundaryJoins n := by
  have hpred : (fun input : ℕ × (ℕ × ℕ) =>
      paletteSouthBoundaryPredicate.run input) =
      (fun input => decide
        (input.2.1 + 1 < input.1 ∧
         ¬ input.2.2 + 1 < input.2.1)) := by
    funext ⟨width, cell⟩
    exact paletteSouthBoundaryPredicate_run width cell
  simp [paletteSouthBoundaryJoinsProgram,
    paletteSouthBoundaryJoins, cellsWithWidthProgram_run,
    List.filter_map, List.map_map, Function.comp_def, hpred]

@[simp] theorem paletteEastBoundaryJoinsProgram_run (n : ℕ) :
    paletteEastBoundaryJoinsProgram.run n =
      paletteEastBoundaryJoins n := by
  have hpred : (fun input : ℕ × (ℕ × ℕ) =>
      paletteEastBoundaryPredicate.run input) =
      (fun input => decide
        (¬ input.2.1 + 1 < input.1 ∧
         input.2.2 + 1 < input.2.1)) := by
    funext ⟨width, cell⟩
    exact paletteEastBoundaryPredicate_run width cell
  simp [paletteEastBoundaryJoinsProgram,
    paletteEastBoundaryJoins, cellsWithWidthProgram_run,
    List.filter_map, List.map_map, Function.comp_def, hpred]

theorem paletteSouthBoundaryJoins_mem_iff (n i j : ℕ) :
    ((i, j), (i + 1, j)) ∈ paletteSouthBoundaryJoins n ↔
      j + 1 = i ∧ i + 1 < n := by
  simp [paletteSouthBoundaryJoins, south, List.mem_map,
    halfMatrixCells_mem_iff]
  omega

theorem paletteEastBoundaryJoins_mem_iff (n i j : ℕ) :
    ((i, j), (i, j + 1)) ∈ paletteEastBoundaryJoins n ↔
      j + 1 < i ∧ i + 1 = n := by
  simp [paletteEastBoundaryJoins, east, List.mem_map,
    halfMatrixCells_mem_iff]
  omega

theorem paletteSouthBoundaryJoins_length_le_square (n : ℕ) :
    (paletteSouthBoundaryJoins n).length ≤ n * n := by
  have h := List.length_filter_le
    (fun cell : ℕ × ℕ =>
      decide (cell.1 + 1 < n ∧ ¬ cell.2 + 1 < cell.1))
    (halfMatrixCells n)
  simp only [paletteSouthBoundaryJoins, List.length_map]
  exact h.trans (halfMatrixCells_length_le_square n)

theorem paletteEastBoundaryJoins_length_le_square (n : ℕ) :
    (paletteEastBoundaryJoins n).length ≤ n * n := by
  have h := List.length_filter_le
    (fun cell : ℕ × ℕ =>
      decide (¬ cell.1 + 1 < n ∧ cell.2 + 1 < cell.1))
    (halfMatrixCells n)
  simp only [paletteEastBoundaryJoins, List.length_map]
  exact h.trans (halfMatrixCells_length_le_square n)

/-- The diagonal bends connect consecutive subdiagonal cells. In
Barbanchon's indexing these identify the northern terminal of
`B_(i+1,i)` with the eastern terminal of `B_(i,i-1)`; here all
indices are zero-based. -/
private noncomputable def hasDiagonalTurnProgram :
    Program (ℕ × (ℕ × ℕ)) Bool WithWidth boolBitEncoding := by
  let cell := projectSecond N Cell
  let row := (projectFirst N N).comp cell
  let column := (projectSecond N N).comp cell
  let adjacent := equal.comp
    ((successor.comp column).fanout row)
  let flags := adjacent.fanout hasSouthProgram
  let both := ofFiniteDomain
    (prodBitEncoding boolBitEncoding boolBitEncoding)
    boolBitEncoding (fun pair : Bool × Bool => pair.1 && pair.2)
  exact both.comp flags

@[simp] private theorem hasDiagonalTurnProgram_run
    (n : ℕ) (cell : ℕ × ℕ) :
    hasDiagonalTurnProgram.run (n, cell) =
      decide (cell.2 + 1 = cell.1 ∧ cell.1 + 1 < n) := by
  rcases cell with ⟨i, j⟩
  simp [hasDiagonalTurnProgram]

private noncomputable def diagonalTurnProgram :
    Program (ℕ × (ℕ × ℕ)) ((ℕ × ℕ) × (ℕ × ℕ))
      WithWidth Join := by
  let cell := projectSecond N Cell
  let row := (projectFirst N N).comp cell
  let next := (successor.comp row).fanout row
  exact next.fanout cell

@[simp] private theorem diagonalTurnProgram_run
    (n : ℕ) (cell : ℕ × ℕ) :
    diagonalTurnProgram.run (n, cell) =
      ((cell.1 + 1, cell.1), cell) := by
  rcases cell with ⟨i, j⟩
  simp [diagonalTurnProgram]

def diagonalTurns (n : ℕ) :
    List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((halfMatrixCells n).filter fun cell =>
    decide (cell.2 + 1 = cell.1 ∧ cell.1 + 1 < n)).map
      fun cell => ((cell.1 + 1, cell.1), cell)

@[no_expose]
noncomputable def diagonalTurnsProgram :
    Program ℕ (List ((ℕ × ℕ) × (ℕ × ℕ)))
      unaryNatBitEncoding Joins :=
  (mapFramedList diagonalTurnProgram).comp
    ((filterFramedList hasDiagonalTurnProgram).comp
      cellsWithWidthProgram)

@[simp] theorem diagonalTurnsProgram_run (n : ℕ) :
    diagonalTurnsProgram.run n = diagonalTurns n := by
  have hpred : (fun input : ℕ × (ℕ × ℕ) =>
      hasDiagonalTurnProgram.run input) =
      (fun input => decide
        (input.2.2 + 1 = input.2.1 ∧
         input.2.1 + 1 < input.1)) := by
    funext ⟨width, cell⟩
    exact hasDiagonalTurnProgram_run width cell
  simp [diagonalTurnsProgram, diagonalTurns,
    cellsWithWidthProgram_run, List.filter_map,
    List.map_map, Function.comp_def, hpred]

theorem diagonalTurns_mem_iff (n i j : ℕ) :
    ((i + 1, i), (i, j)) ∈ diagonalTurns n ↔
      j + 1 = i ∧ i + 1 < n := by
  simp [diagonalTurns, List.mem_map,
    halfMatrixCells_mem_iff]
  omega

theorem diagonalTurns_length_le_square (n : ℕ) :
    (diagonalTurns n).length ≤ n * n := by
  have h := List.length_filter_le
    (fun cell : ℕ × ℕ =>
      decide (cell.2 + 1 = cell.1 ∧ cell.1 + 1 < n))
    (halfMatrixCells n)
  simp only [diagonalTurns, List.length_map]
  exact h.trans (halfMatrixCells_length_le_square n)

/-- All combinatorial resources for the paper's lower-triangular
crossing grid, in one explicit output type. -/
abbrev GridResources :=
  List ((ℕ × ℕ) × Bool) ×
    (List ((ℕ × ℕ) × (ℕ × ℕ)) ×
      (List ((ℕ × ℕ) × (ℕ × ℕ)) ×
        (List ((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
          List ((ℕ × ℕ) × (ℕ × ℕ)))))

local notation "Resources" =>
  prodBitEncoding Marks
    (prodBitEncoding Joins
      (prodBitEncoding Joins
        (prodBitEncoding Triples Joins)))

def gridResources (graph : NumberedThreeColouringGraph) :
    GridResources :=
  (halfMatrixSchedule graph.vertexCount
      (graph.edges.map fun edge => (edge.1.val, edge.2.val)),
   (southJoins graph.vertexCount,
    (eastJoins graph.vertexCount,
     (paletteTriples graph.vertexCount,
      diagonalTurns graph.vertexCount))))

private noncomputable def graphUnaryWidthProgram :
    Program NumberedThreeColouringGraph ℕ
      numberedThreeColouringBitEncoding unaryNatBitEncoding :=
  (projectFirst unaryNatBitEncoding (listBitEncoding N)).comp
    NumberedThreeColouringPublicParser.graphUnaryFieldsProgram

@[simp] private theorem graphUnaryWidthProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphUnaryWidthProgram.run graph = graph.vertexCount := by
  simp [graphUnaryWidthProgram]

/-- The complete graph-to-grid combinatorial packet. Its requested
boxes, shared-side joins, palette duplicators and diagonal turns
are all printed by compositional standard-TM2 programs. -/
@[no_expose]
noncomputable def graphGridResourcesProgram :
    Program NumberedThreeColouringGraph GridResources
      numberedThreeColouringBitEncoding Resources := by
  let south := southJoinsProgram.comp graphUnaryWidthProgram
  let east := eastJoinsProgram.comp graphUnaryWidthProgram
  let palettes := paletteTriplesProgram.comp graphUnaryWidthProgram
  let turns := diagonalTurnsProgram.comp graphUnaryWidthProgram
  exact graphHalfMatrixScheduleProgram.fanout
    (south.fanout (east.fanout (palettes.fanout turns)))

@[simp] theorem graphGridResourcesProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphGridResourcesProgram.run graph =
      gridResources graph := by
  simp [graphGridResourcesProgram, gridResources]

/-- Across all five request families the packet contains at most
`5n²` records, where the public graph word pays for `n` in unary. -/
theorem gridResources_recordCount_le
    (graph : NumberedThreeColouringGraph) :
    (gridResources graph).1.length +
      (gridResources graph).2.1.length +
      (gridResources graph).2.2.1.length +
      (gridResources graph).2.2.2.1.length +
      (gridResources graph).2.2.2.2.length ≤
        5 * graph.vertexCount * graph.vertexCount := by
  unfold gridResources
  have hmark := graphHalfMatrixSchedule_length_le_square graph
  rw [graphHalfMatrixScheduleProgram_run] at hmark
  have hsouth := southJoins_length_le_square graph.vertexCount
  have heast := eastJoins_length_le_square graph.vertexCount
  have hpalette := paletteTriples_length_le_square graph.vertexCount
  have hturn := diagonalTurns_length_le_square graph.vertexCount
  simp only at hmark ⊢
  calc
    _ ≤ 5 * (graph.vertexCount * graph.vertexCount) := by omega
    _ = 5 * graph.vertexCount * graph.vertexCount := by ring

theorem graphGridResources_polytime :
    Undec.Core.Holant.Complexity.PolytimeComputable
      numberedThreeColouringBitEncoding Resources
      graphGridResourcesProgram.run :=
  graphGridResourcesProgram.polytime

theorem graphGridResources_outputSize :
    Undec.Core.Holant.Complexity.PolynomialOutputSize
      numberedThreeColouringBitEncoding Resources
      graphGridResourcesProgram.run :=
  graphGridResourcesProgram.outputSize

/-- The complete palette packet extends the interior resources by
the two boundary duplicator families. The older `gridResources`
packet is retained as its first component for existing consumers. -/
abbrev FullGridResources :=
  GridResources ×
    (List ((ℕ × ℕ) × (ℕ × ℕ)) ×
      List ((ℕ × ℕ) × (ℕ × ℕ)))

local notation "FullResources" =>
  prodBitEncoding Resources (prodBitEncoding Joins Joins)

def fullGridResources (graph : NumberedThreeColouringGraph) :
    FullGridResources :=
  (gridResources graph,
    (paletteSouthBoundaryJoins graph.vertexCount,
     paletteEastBoundaryJoins graph.vertexCount))

@[no_expose]
noncomputable def graphFullGridResourcesProgram :
    Program NumberedThreeColouringGraph FullGridResources
      numberedThreeColouringBitEncoding FullResources :=
  graphGridResourcesProgram.fanout
    ((paletteSouthBoundaryJoinsProgram.comp
      graphUnaryWidthProgram).fanout
      (paletteEastBoundaryJoinsProgram.comp
        graphUnaryWidthProgram))

@[simp] theorem graphFullGridResourcesProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphFullGridResourcesProgram.run graph =
      fullGridResources graph := by
  simp [graphFullGridResourcesProgram, fullGridResources]

/-- The full source-paid request packet has at most seven quadratic
families; every record is accounted for by the public unary width. -/
theorem fullGridResources_recordCount_le
    (graph : NumberedThreeColouringGraph) :
    (fullGridResources graph).1.1.length +
      (fullGridResources graph).1.2.1.length +
      (fullGridResources graph).1.2.2.1.length +
      (fullGridResources graph).1.2.2.2.1.length +
      (fullGridResources graph).1.2.2.2.2.length +
      (fullGridResources graph).2.1.length +
      (fullGridResources graph).2.2.length ≤
        7 * graph.vertexCount * graph.vertexCount := by
  have hbase := gridResources_recordCount_le graph
  have hsouth :=
    paletteSouthBoundaryJoins_length_le_square graph.vertexCount
  have heast :=
    paletteEastBoundaryJoins_length_le_square graph.vertexCount
  simp only [fullGridResources] at *
  nlinarith

theorem graphFullGridResources_polytime :
    Undec.Core.Holant.Complexity.PolytimeComputable
      numberedThreeColouringBitEncoding FullResources
      graphFullGridResourcesProgram.run :=
  graphFullGridResourcesProgram.polytime

theorem graphFullGridResources_outputSize :
    Undec.Core.Holant.Complexity.PolynomialOutputSize
      numberedThreeColouringBitEncoding FullResources
      graphFullGridResourcesProgram.run :=
  graphFullGridResourcesProgram.outputSize

end Undec.Core.Holant.Problem.NumberedThreeColouringHalfMatrixGlueSchedule
