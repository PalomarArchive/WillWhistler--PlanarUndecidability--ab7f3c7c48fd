module

public import Undec.Core.Holant.Problem.NumberedThreeColouringEndpointPairsProgram
public import Undec.Core.Holant.Problem.NumberedThreeColouringUnaryFieldsParser
public import Undec.Core.Holant.Complexity.Structured.UnaryRange
public import Undec.Core.Holant.Complexity.Structured.FramedListCartesian
public import Undec.Core.Holant.Complexity.Structured.FramedListFilter
public import Undec.Core.Holant.Complexity.Structured.FramedListAnyBool
public import Undec.Core.Holant.Complexity.Structured.Natural
public import Mathlib.Tactic

/-!
# Source-paid lower-triangular adjacency-grid schedule

Barbanchon's unrestricted planarization places one crossing box in
each cell `(i,j)` of the lower-triangular half adjacency matrix,
where `j < i < vertexCount`. The public vertex count is unary. This
module prints that exact ordered cell list using framed Cartesian
enumeration and a checked binary comparison. It makes no physical
planarity claim.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringHalfMatrixSchedule

open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "Pair" => prodBitEncoding N N
local notation "Pairs" => listBitEncoding Pair
local notation "Candidate" => prodBitEncoding Pair Pair
local notation "B" => boolBitEncoding

/-- Row-major lower-triangular grid cells, using zero-based source
vertex indices. -/
def halfMatrixCells (n : ℕ) : List (ℕ × ℕ) :=
  ((List.range n).flatMap fun i =>
    (List.range n).map fun j => (i, j)).filter
      (fun cell => decide (cell.2 < cell.1))

private noncomputable def strictLowerPredicate :
    Program (ℕ × ℕ) Bool Pair boolBitEncoding :=
  lessThan.comp
    ((projectSecond N N).fanout (projectFirst N N))

@[simp] private theorem strictLowerPredicate_run (i j : ℕ) :
    strictLowerPredicate.run (i, j) = decide (j < i) := by
  simp [strictLowerPredicate]

/-- Every candidate is generated from two physical unary markers;
the strict comparison removes the diagonal and upper triangle. -/
@[no_expose]
noncomputable def halfMatrixCellsProgram :
    Program ℕ (List (ℕ × ℕ)) unaryNatBitEncoding Pairs := by
  let all := (cartesianFramedList N N).comp
    (unaryRange.fanout unaryRange)
  exact (filterFramedList strictLowerPredicate).comp all

@[simp] theorem halfMatrixCellsProgram_run (n : ℕ) :
    halfMatrixCellsProgram.run n = halfMatrixCells n := by
  have hpred : strictLowerPredicate.run =
      (fun cell : ℕ × ℕ => decide (cell.2 < cell.1)) := by
    funext ⟨i, j⟩
    exact strictLowerPredicate_run i j
  simp [halfMatrixCellsProgram, halfMatrixCells,
    List.flatMap, List.map_map, hpred]

/-- The list contains precisely the positions of the strict lower
half of the `n × n` adjacency matrix. -/
theorem halfMatrixCells_mem_iff (n i j : ℕ) :
    (i, j) ∈ halfMatrixCells n ↔
      j < i ∧ i < n := by
  simp [halfMatrixCells, List.mem_flatMap]
  omega

/-- Every lower-triangular grid position occurs once. -/
theorem halfMatrixCells_nodup (n : ℕ) :
    (halfMatrixCells n).Nodup := by
  apply List.Nodup.filter
  simpa [List.product, SProd.sprod] using
    (List.nodup_range (n := n)).product
      (List.nodup_range (n := n))

/-- No printed position is backed by more than one source cell. -/
theorem halfMatrixCells_length_le_square (n : ℕ) :
    (halfMatrixCells n).length ≤ n * n := by
  unfold halfMatrixCells
  have hfilter := List.length_filter_le
    (fun cell : ℕ × ℕ => decide (cell.2 < cell.1))
    ((List.range n).flatMap fun i =>
      (List.range n).map fun j => (i, j))
  simpa [List.length_flatMap] using hfilter

/-- The generated list is a proof-carrying standard-TM2 program,
including polynomial output growth under its unary input encoding. -/
theorem halfMatrixCells_polytime :
    Undec.Core.Holant.Complexity.PolytimeComputable
      unaryNatBitEncoding Pairs halfMatrixCellsProgram.run :=
  halfMatrixCellsProgram.polytime

theorem halfMatrixCells_outputSize :
    Undec.Core.Holant.Complexity.PolynomialOutputSize
      unaryNatBitEncoding Pairs halfMatrixCellsProgram.run :=
  halfMatrixCellsProgram.outputSize

/-- An ordered source edge occupies a lower-triangular cell when its
two endpoints are the cell's two vertex labels, in either order. -/
def edgeMatchesCell (cell edge : ℕ × ℕ) : Bool :=
  (decide (cell.1 = edge.1) && decide (cell.2 = edge.2)) ||
    (decide (cell.1 = edge.2) && decide (cell.2 = edge.1))

theorem edgeMatchesCell_eq_true_iff (cell edge : ℕ × ℕ) :
    edgeMatchesCell cell edge = true ↔
      (edge = cell ∨ edge = (cell.2, cell.1)) := by
  rcases cell with ⟨i, j⟩
  rcases edge with ⟨a, b⟩
  simp [edgeMatchesCell, Prod.mk.injEq]
  omega

/-- Four binary equality tests followed by a fixed Boolean table.
The operation reads one physical edge frame and one cell frame. -/
noncomputable def edgeMatchesCellProgram :
    Program ((ℕ × ℕ) × (ℕ × ℕ)) Bool Candidate B := by
  let cell := projectFirst Pair Pair
  let edge := projectSecond Pair Pair
  let first (program : Program _ _ Candidate Pair) :=
    (projectFirst N N).comp program
  let second (program : Program _ _ Candidate Pair) :=
    (projectSecond N N).comp program
  let ia := equal.comp ((first cell).fanout (first edge))
  let jb := equal.comp ((second cell).fanout (second edge))
  let ib := equal.comp ((first cell).fanout (second edge))
  let ja := equal.comp ((second cell).fanout (first edge))
  let flags := (ia.fanout jb).fanout (ib.fanout ja)
  let table := ofFiniteDomain
    (prodBitEncoding (prodBitEncoding B B) (prodBitEncoding B B))
    B (fun p : (Bool × Bool) × (Bool × Bool) =>
      (p.1.1 && p.1.2) || (p.2.1 && p.2.2))
  exact (table.comp flags).transport
    (fun input => edgeMatchesCell input.1 input.2)
    (by
      rintro ⟨⟨i, j⟩, ⟨a, b⟩⟩
      simp [edgeMatchesCell, table, flags, ia, jb, ib, ja,
        cell, edge, first, second])

@[simp] theorem edgeMatchesCellProgram_run
    (cell edge : ℕ × ℕ) :
    edgeMatchesCellProgram.run (cell, edge) =
      edgeMatchesCell cell edge := rfl

/-- A cell is marked if one of the physically supplied source edge
occurrences occupies it. The program preserves duplicates in its
scan but records only the Boolean adjacency bit. -/
noncomputable def cellOccupiedProgram :
    Program ((ℕ × ℕ) × List (ℕ × ℕ)) Bool
      (prodBitEncoding Pair Pairs) B :=
  anyBoolFramedListProgram.comp
    (retainedWordRow edgeMatchesCellProgram)

def cellOccupied (cell : ℕ × ℕ) (edges : List (ℕ × ℕ)) : Bool :=
  (edges.map (edgeMatchesCell cell)).foldl (fun acc flag => acc || flag) false

@[simp] theorem cellOccupiedProgram_run
    (cell : ℕ × ℕ) (edges : List (ℕ × ℕ)) :
    cellOccupiedProgram.run (cell, edges) =
      cellOccupied cell edges := by
  simp [cellOccupiedProgram, cellOccupied]

theorem cellOccupied_eq_true_iff
    (cell : ℕ × ℕ) (edges : List (ℕ × ℕ)) :
    cellOccupied cell edges = true ↔
      ∃ edge ∈ edges,
        edge = cell ∨ edge = (cell.2, cell.1) := by
  change anyBoolFramedListProgram.run
      (edges.map (edgeMatchesCell cell)) = true ↔ _
  rw [anyBoolFramedListProgram_eq_true_iff]
  simp [List.mem_map, edgeMatchesCell_eq_true_iff]

local notation "Mark" => prodBitEncoding Pair B
local notation "Marks" => listBitEncoding Mark

/-- Pair each physical cell with the exact adjacency bit obtained by
scanning the complete framed edge list. -/
noncomputable def markCellProgram :
    Program (List (ℕ × ℕ) × (ℕ × ℕ))
      ((ℕ × ℕ) × Bool)
      (prodBitEncoding Pairs Pair) Mark := by
  let cell := projectSecond Pairs Pair
  let occupied := cellOccupiedProgram.comp
    (swapProduct Pairs Pair)
  exact cell.fanout occupied

@[simp] theorem markCellProgram_run
    (edges : List (ℕ × ℕ)) (cell : ℕ × ℕ) :
    markCellProgram.run (edges, cell) =
      (cell, cellOccupied cell edges) := by
  simp [markCellProgram]

/-- Retain the whole ordered source edge list while marking every
cell of a supplied lower-triangular list. -/
noncomputable def markCellsProgram :
    Program (List (ℕ × ℕ) × List (ℕ × ℕ))
      (List ((ℕ × ℕ) × Bool))
      (prodBitEncoding Pairs Pairs) Marks :=
  retainedWordRow markCellProgram

@[simp] theorem markCellsProgram_run
    (edges cells : List (ℕ × ℕ)) :
    markCellsProgram.run (edges, cells) =
      cells.map fun cell => (cell, cellOccupied cell edges) := by
  simp [markCellsProgram]

/-- The canonical half-matrix crossing-grid request table. Every
cell receives exactly one requested box and a Boolean instruction
for the optional source edge between its two crossing wires. -/
def halfMatrixSchedule (n : ℕ) (edges : List (ℕ × ℕ)) :
    List ((ℕ × ℕ) × Bool) :=
  (halfMatrixCells n).map fun cell =>
    (cell, cellOccupied cell edges)

/-- Generate the complete table from the public numbered graph word.
The unary width, complete edge list, pair grouping, Cartesian grid,
and membership scan each carry a standard-TM2 polynomial-time witness. -/
noncomputable def graphHalfMatrixScheduleProgram :
    Program NumberedThreeColouringGraph
      (List ((ℕ × ℕ) × Bool))
      numberedThreeColouringBitEncoding Marks := by
  let unaryWidth :=
    (projectFirst unaryNatBitEncoding (listBitEncoding N)).comp
      NumberedThreeColouringPublicParser.graphUnaryFieldsProgram
  let cells := halfMatrixCellsProgram.comp unaryWidth
  let edges :=
    NumberedThreeColouringPublicParser.graphEndpointPairsProgram
  exact markCellsProgram.comp (edges.fanout cells)

@[simp] theorem graphHalfMatrixScheduleProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphHalfMatrixScheduleProgram.run graph =
      halfMatrixSchedule graph.vertexCount
        (graph.edges.map fun edge => (edge.1.val, edge.2.val)) := by
  simp [graphHalfMatrixScheduleProgram,
    halfMatrixSchedule,
    NumberedThreeColouringPublicParser.endpointPairs_numericEndpoints]

/-- The number of physical box requests is bounded quadratically by
the unary vertex budget in the graph's public word. -/
theorem graphHalfMatrixSchedule_length_le_square
    (graph : NumberedThreeColouringGraph) :
    (graphHalfMatrixScheduleProgram.run graph).length ≤
      graph.vertexCount * graph.vertexCount := by
  rw [graphHalfMatrixScheduleProgram_run]
  simpa [halfMatrixSchedule] using
    halfMatrixCells_length_le_square graph.vertexCount

theorem halfMatrixSchedule_nodup
    (n : ℕ) (edges : List (ℕ × ℕ)) :
    (halfMatrixSchedule n edges).Nodup := by
  unfold halfMatrixSchedule
  apply (halfMatrixCells_nodup n).map
  intro first second heq
  exact congrArg Prod.fst heq

/-- A marked request is exactly one lower-triangle cell occupied by a
source edge in either orientation. -/
theorem halfMatrixSchedule_marked_mem_iff
    (n : ℕ) (edges : List (ℕ × ℕ)) (i j : ℕ) :
    ((i, j), true) ∈ halfMatrixSchedule n edges ↔
      j < i ∧ i < n ∧
        ∃ edge ∈ edges,
          edge = (i, j) ∨ edge = (j, i) := by
  simp [halfMatrixSchedule, List.mem_map,
    halfMatrixCells_mem_iff, cellOccupied_eq_true_iff,
    and_assoc]

/-- On an official graph input the mark at `(i,j)` is exactly the
presence of one of its original ordered edge occurrences, in either
orientation. The source edge list and duplicates are not reordered. -/
theorem graphHalfMatrixSchedule_marked_mem_iff
    (graph : NumberedThreeColouringGraph) (i j : ℕ) :
    ((i, j), true) ∈ graphHalfMatrixScheduleProgram.run graph ↔
      j < i ∧ i < graph.vertexCount ∧
        ∃ edge ∈ graph.edges,
          (edge.1.val, edge.2.val) = (i, j) ∨
          (edge.1.val, edge.2.val) = (j, i) := by
  rw [graphHalfMatrixScheduleProgram_run,
    halfMatrixSchedule_marked_mem_iff]
  simp only [List.mem_map]
  aesop

/-- Every grid request is counted once and the number of requests is
at most the square of the official public graph word length. -/
theorem graphHalfMatrixSchedule_sourceLengthBound
    (graph : NumberedThreeColouringGraph) :
    (graphHalfMatrixScheduleProgram.run graph).length ≤
      graph.encode.length * graph.encode.length := by
  have hvertex := graph.vertexCount_le_encode_length
  calc
    _ ≤ graph.vertexCount * graph.vertexCount :=
      graphHalfMatrixSchedule_length_le_square graph
    _ ≤ graph.encode.length * graph.encode.length := by
      exact Nat.mul_le_mul hvertex hvertex

theorem graphHalfMatrixSchedule_polytime :
    Undec.Core.Holant.Complexity.PolytimeComputable
      numberedThreeColouringBitEncoding Marks
      graphHalfMatrixScheduleProgram.run :=
  graphHalfMatrixScheduleProgram.polytime

theorem graphHalfMatrixSchedule_outputSize :
    Undec.Core.Holant.Complexity.PolynomialOutputSize
      numberedThreeColouringBitEncoding Marks
      graphHalfMatrixScheduleProgram.run :=
  graphHalfMatrixScheduleProgram.outputSize

end Undec.Core.Holant.Problem.NumberedThreeColouringHalfMatrixSchedule
