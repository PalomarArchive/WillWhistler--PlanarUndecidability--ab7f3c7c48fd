module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHalfMatrixGlueSchedule
public import Undec.Core.Holant.Problem.PlanarThreeColouringPrismPhysicalFullMap
public import Undec.Core.Holant.Problem.PlanarThreeColouringBooleanCrossoverGuards
public import Undec.Core.Holant.Problem.PlanarPottsDartExpansionNumeric
public import Undec.Core.Holant.Complexity.Structured.FramedListMap
public import Undec.Core.Holant.Complexity.Structured.FramedListFilter
public import Mathlib.Tactic

/-!
# The fixed physical table inventory for the triangular planarizer

This is the first stage of the public physical compiler. It prints the
rotation and pairing rows of one guarded crossing for every requested
lower-triangular cell, and the rows of one full prism for every marked
cell. The two lists retain the checked cell order and coordinates. The
output is a table inventory, before any physical side gluing or optional
source-edge insertion. In particular, it makes no assertion about the
planarity or colouring count of an assembled grid.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalCellTablesProgram

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Complexity.Structured
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHalfMatrixGlueSchedule
open Potts

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Rows" => prodBitEncoding NL NL
local notation "Cell" => prodBitEncoding N N
local notation "Mark" => prodBitEncoding Cell boolBitEncoding
local notation "Marks" => listBitEncoding Mark
local notation "CellRows" => prodBitEncoding Cell Rows
local notation "CellRowsList" => listBitEncoding CellRows
local notation "Packet" => prodBitEncoding CellRowsList CellRowsList
local notation "Join" => prodBitEncoding Cell Cell
local notation "Joins" => listBitEncoding Join
local notation "Triple" => prodBitEncoding Cell Join
local notation "Triples" => listBitEncoding Triple
local notation "GridResourceEncoding" =>
  prodBitEncoding Marks
    (prodBitEncoding Joins
      (prodBitEncoding Joins
        (prodBitEncoding Triples Joins)))
local notation "FullResourceEncoding" =>
  prodBitEncoding GridResourceEncoding
    (prodBitEncoding Joins Joins)

/-- Both fixed maps are certified plane inputs before their rows are
exported. The Boolean flag in the source schedule is not a planarity
certificate for their subsequent gluing. -/
def fullPrismInput : PlanarPottsInput :=
  ⟨prismPhysicalFullCode, prismPhysicalFullCode_isPlane⟩

def fullPrismTables : List ℕ × List ℕ :=
  numericPottsTables fullPrismInput

def guardedCrossingTables : List ℕ × List ℕ :=
  numericPottsTables booleanCrossGuardedInput

theorem fullPrismTables_lengths :
    fullPrismTables.1.length = 330 ∧
      fullPrismTables.2.length = 330 := by
  simp [fullPrismTables, fullPrismInput,
    prismPhysicalFullCode_dartCount]

theorem guardedCrossingTables_lengths :
    guardedCrossingTables.1.length = 740 ∧
      guardedCrossingTables.2.length = 740 := by
  simp [guardedCrossingTables, booleanCrossGuardedInput_code,
    booleanCrossGuardedCode_dartCount]

/-- First component: all crossing blocks. Second component: prism
blocks requested by true edge marks. These are independently numbered
fixed tables; joining their boundary ports is a later construction. -/
abbrev PhysicalCellTablePacket :=
  List ((ℕ × ℕ) × (List ℕ × List ℕ)) ×
    List ((ℕ × ℕ) × (List ℕ × List ℕ))

def cellTables (requests : List ((ℕ × ℕ) × Bool)) :
    PhysicalCellTablePacket :=
  (requests.map fun request =>
      (request.1, guardedCrossingTables),
    (requests.filter fun request => request.2).map fun request =>
      (request.1, fullPrismTables))

noncomputable def graphCellTables (graph : NumberedThreeColouringGraph) :
    PhysicalCellTablePacket :=
  cellTables (graphHalfMatrixScheduleProgram.run graph)

private noncomputable def crossingRowProgram :
    Program ((ℕ × ℕ) × Bool)
      ((ℕ × ℕ) × (List ℕ × List ℕ)) Mark CellRows :=
  (projectFirst Cell boolBitEncoding).fanout
    (constant Mark Rows guardedCrossingTables)

private noncomputable def prismRowProgram :
    Program ((ℕ × ℕ) × Bool)
      ((ℕ × ℕ) × (List ℕ × List ℕ)) Mark CellRows :=
  (projectFirst Cell boolBitEncoding).fanout
    (constant Mark Rows fullPrismTables)

private noncomputable def markedRequestProgram :
    Program (List ((ℕ × ℕ) × Bool))
      (List ((ℕ × ℕ) × Bool)) Marks Marks :=
  filterFramedList (projectSecond Cell boolBitEncoding)

/-- Every copied constant row and every Boolean filter is accounted
for by structured standard-TM2 programs. -/
@[no_expose]
noncomputable def cellTablesProgram :
    Program (List ((ℕ × ℕ) × Bool))
      PhysicalCellTablePacket Marks Packet :=
  (mapFramedList crossingRowProgram).fanout
    ((mapFramedList prismRowProgram).comp markedRequestProgram)

@[simp] theorem cellTablesProgram_run
    (requests : List ((ℕ × ℕ) × Bool)) :
    cellTablesProgram.run requests = cellTables requests := by
  have hcross : crossingRowProgram.run =
      (fun request => (request.1, guardedCrossingTables)) := by
    funext request
    simp [crossingRowProgram]
  have hprism : prismRowProgram.run =
      (fun request => (request.1, fullPrismTables)) := by
    funext request
    simp [prismRowProgram]
  have hmark : (projectSecond Cell boolBitEncoding).run =
      (fun request : (ℕ × ℕ) × Bool => request.2) := rfl
  simp [cellTablesProgram, cellTables, markedRequestProgram,
    hcross, hprism, hmark]

/-- Source-paid compiler from the official unary-width numbered graph
word to the exact inventory of fixed physical map tables. -/
noncomputable def graphCellTablesProgram :
    Program NumberedThreeColouringGraph PhysicalCellTablePacket
      numberedThreeColouringBitEncoding Packet :=
  cellTablesProgram.comp graphHalfMatrixScheduleProgram

@[simp] theorem graphCellTablesProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphCellTablesProgram.run graph = graphCellTables graph := by
  simp [graphCellTablesProgram, graphCellTables]

theorem graphCellTables_polytime :
    Undec.Core.Holant.Complexity.PolytimeComputable
      numberedThreeColouringBitEncoding Packet
      graphCellTablesProgram.run :=
  graphCellTablesProgram.polytime

theorem graphCellTables_outputSize :
    Undec.Core.Holant.Complexity.PolynomialOutputSize
      numberedThreeColouringBitEncoding Packet
      graphCellTablesProgram.run :=
  graphCellTablesProgram.outputSize

/-- Preserve all seven checked request families alongside the table
inventory. The first projection is exactly the existing source-paid
gluing packet; the second is the table inventory printed above. -/
abbrev PhysicalPreparationPacket :=
  FullGridResources × PhysicalCellTablePacket

noncomputable def graphPhysicalPreparationProgram :
    Program NumberedThreeColouringGraph PhysicalPreparationPacket
      numberedThreeColouringBitEncoding
      (prodBitEncoding FullResourceEncoding Packet) :=
  graphFullGridResourcesProgram.fanout graphCellTablesProgram

@[simp] theorem graphPhysicalPreparationProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphPhysicalPreparationProgram.run graph =
      (fullGridResources graph, graphCellTables graph) := by
  simp [graphPhysicalPreparationProgram]

theorem graphPhysicalPreparation_polytime :
    Undec.Core.Holant.Complexity.PolytimeComputable
      numberedThreeColouringBitEncoding
      (prodBitEncoding FullResourceEncoding Packet)
      graphPhysicalPreparationProgram.run :=
  graphPhysicalPreparationProgram.polytime

theorem graphPhysicalPreparation_outputSize :
    Undec.Core.Holant.Complexity.PolynomialOutputSize
      numberedThreeColouringBitEncoding
      (prodBitEncoding FullResourceEncoding Packet)
      graphPhysicalPreparationProgram.run :=
  graphPhysicalPreparationProgram.outputSize

/-- Exactly one crossing block is printed per scheduled cell. -/
theorem cellTables_crossing_length
    (requests : List ((ℕ × ℕ) × Bool)) :
    (cellTables requests).1.length = requests.length := by
  simp [cellTables]

/-- Every prism block is paid for by a distinct marked cell request. -/
theorem cellTables_prism_length_le
    (requests : List ((ℕ × ℕ) × Bool)) :
    (cellTables requests).2.length ≤ requests.length := by
  simpa [cellTables] using
    (List.length_filter_le (fun request : (ℕ × ℕ) × Bool =>
      request.2) requests)

theorem graphCellTables_crossing_length_le_square
    (graph : NumberedThreeColouringGraph) :
    (graphCellTables graph).1.length ≤
      graph.vertexCount * graph.vertexCount := by
  rw [graphCellTables, cellTables_crossing_length]
  exact graphHalfMatrixSchedule_length_le_square graph

theorem graphCellTables_prism_length_le_square
    (graph : NumberedThreeColouringGraph) :
    (graphCellTables graph).2.length ≤
      graph.vertexCount * graph.vertexCount := by
  exact (cellTables_prism_length_le _).trans
    (graphHalfMatrixSchedule_length_le_square graph)

/-- The crossing inventory follows the source schedule exactly,
including its order and all unmarked entries. -/
theorem graphCellTables_crossing_eq_schedule
    (graph : NumberedThreeColouringGraph) :
    (graphCellTables graph).1 =
      (graphHalfMatrixScheduleProgram.run graph).map
        (fun request => (request.1, guardedCrossingTables)) := by
  rfl

/-- The prism inventory is exactly the true-mark sublist of the same
checked schedule. In particular, duplicate source edges do not print
duplicate prism blocks. -/
theorem graphCellTables_prism_eq_marked
    (graph : NumberedThreeColouringGraph) :
    (graphCellTables graph).2 =
      ((graphHalfMatrixScheduleProgram.run graph).filter
        (fun request => request.2)).map
          (fun request => (request.1, fullPrismTables)) := by
  rfl

theorem graphCellTables_prism_mem_iff
    (graph : NumberedThreeColouringGraph) (cell : ℕ × ℕ) :
    (cell, fullPrismTables) ∈ (graphCellTables graph).2 ↔
      (cell, true) ∈ graphHalfMatrixScheduleProgram.run graph := by
  rw [graphCellTables_prism_eq_marked]
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨request, ⟨hrequest, hmark⟩, hcell⟩
    cases request with
    | mk coordinates marked =>
        simp only [Prod.mk.injEq] at hcell
        simp only at hmark
        cases marked
        · contradiction
        · simpa [hcell.1] using hrequest
  · intro hrequest
    exact ⟨(cell, true), ⟨hrequest, rfl⟩, rfl⟩

theorem graphCellTables_prism_edge_iff
    (graph : NumberedThreeColouringGraph) (i j : ℕ) :
    ((i, j), fullPrismTables) ∈ (graphCellTables graph).2 ↔
      j < i ∧ i < graph.vertexCount ∧
        ∃ edge ∈ graph.edges,
          (edge.1.val, edge.2.val) = (i, j) ∨
          (edge.1.val, edge.2.val) = (j, i) := by
  rw [graphCellTables_prism_mem_iff,
    graphHalfMatrixSchedule_marked_mem_iff]

/-- The number of darts in the copied blocks, before identifying any
of them, is at most 1070 per lower-triangular request. -/
def printedDartBudget (packet : PhysicalCellTablePacket) : ℕ :=
  740 * packet.1.length + 330 * packet.2.length

theorem graphCellTables_printedDartBudget
    (graph : NumberedThreeColouringGraph) :
    printedDartBudget (graphCellTables graph) ≤
      1070 * (graph.vertexCount * graph.vertexCount) := by
  unfold printedDartBudget
  have hcross := graphCellTables_crossing_length_le_square graph
  have hprism := graphCellTables_prism_length_le_square graph
  omega

theorem graphCellTables_sourcePaidDartBudget
    (graph : NumberedThreeColouringGraph) :
    printedDartBudget (graphCellTables graph) ≤
      1070 * (graph.encode.length * graph.encode.length) := by
  calc
    _ ≤ 1070 * (graph.vertexCount * graph.vertexCount) :=
      graphCellTables_printedDartBudget graph
    _ ≤ 1070 * (graph.encode.length * graph.encode.length) := by
      apply Nat.mul_le_mul_left
      exact Nat.mul_le_mul graph.vertexCount_le_encode_length
        graph.vertexCount_le_encode_length

/-- At most nine quadratic records are printed: seven existing join
families and at most two table blocks per lower-triangle cell. -/
def preparationRecordCount (packet : PhysicalPreparationPacket) : ℕ :=
  packet.1.1.1.length +
    packet.1.1.2.1.length +
    packet.1.1.2.2.1.length +
    packet.1.1.2.2.2.1.length +
    packet.1.1.2.2.2.2.length +
    packet.1.2.1.length +
    packet.1.2.2.length +
    packet.2.1.length + packet.2.2.length

theorem graphPhysicalPreparation_recordCount_le
    (graph : NumberedThreeColouringGraph) :
    preparationRecordCount
        (graphPhysicalPreparationProgram.run graph) ≤
      9 * graph.vertexCount * graph.vertexCount := by
  have hresource := fullGridResources_recordCount_le graph
  have hcross := graphCellTables_crossing_length_le_square graph
  have hprism := graphCellTables_prism_length_le_square graph
  rw [graphPhysicalPreparationProgram_run]
  unfold preparationRecordCount
  nlinarith

/-- The fixed numeric blocks have two rows of exactly their stated
dart count. This bounds the emitted table entries by twice the dart
budget, separately from any later index shifts during gluing. -/
theorem cellTables_rows_exact
    (requests : List ((ℕ × ℕ) × Bool)) :
    (cellTables requests).1.map
        (fun entry => entry.2.1.length + entry.2.2.length) =
          List.replicate requests.length 1480 ∧
    (cellTables requests).2.map
        (fun entry => entry.2.1.length + entry.2.2.length) =
          List.replicate (requests.filter fun request => request.2).length 660 := by
  obtain ⟨hc1, hc2⟩ := guardedCrossingTables_lengths
  obtain ⟨hp1, hp2⟩ := fullPrismTables_lengths
  constructor <;>
    simp [cellTables, List.map_map, Function.comp_def,
      hc1, hc2, hp1, hp2]

def printedTableEntryCount (packet : PhysicalCellTablePacket) : ℕ :=
  (packet.1.map fun entry =>
    entry.2.1.length + entry.2.2.length).sum +
  (packet.2.map fun entry =>
    entry.2.1.length + entry.2.2.length).sum

theorem graphCellTables_printedTableEntryCount
    (graph : NumberedThreeColouringGraph) :
    printedTableEntryCount (graphCellTables graph) =
      2 * printedDartBudget (graphCellTables graph) := by
  let requests := graphHalfMatrixScheduleProgram.run graph
  obtain ⟨hcross, hprism⟩ := cellTables_rows_exact requests
  change printedTableEntryCount (cellTables requests) =
    2 * printedDartBudget (cellTables requests)
  unfold printedTableEntryCount printedDartBudget
  rw [hcross, hprism]
  simp only [List.sum_replicate,
    cellTables_crossing_length]
  simp [cellTables]
  omega

theorem graphCellTables_printedTableEntryCount_le
    (graph : NumberedThreeColouringGraph) :
    printedTableEntryCount (graphCellTables graph) ≤
      2140 * (graph.vertexCount * graph.vertexCount) := by
  rw [graphCellTables_printedTableEntryCount]
  have h := graphCellTables_printedDartBudget graph
  omega

theorem graphCellTables_sourcePaidTableEntryCount
    (graph : NumberedThreeColouringGraph) :
    printedTableEntryCount (graphCellTables graph) ≤
      2140 * (graph.encode.length * graph.encode.length) := by
  rw [graphCellTables_printedTableEntryCount]
  have h := graphCellTables_sourcePaidDartBudget graph
  omega

end Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalCellTablesProgram
