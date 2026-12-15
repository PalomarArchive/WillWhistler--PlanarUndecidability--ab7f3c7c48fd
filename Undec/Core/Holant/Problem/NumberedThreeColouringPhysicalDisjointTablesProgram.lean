module

public import Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalCellTablesProgram
public import Undec.Core.Holant.Problem.PlanarPottsDisjointSumListProgram
public import Undec.Core.Holant.Complexity.Structured.FramedListEnumerate
public import Undec.Core.Holant.Complexity.Structured.FramedListLength
public import Undec.Core.Holant.Complexity.Structured.FramedListAppend
public import Undec.Core.Holant.Complexity.Structured.NaturalMultiplication
public import Mathlib.Tactic

/-!
# Numbered disjoint physical blocks for the triangular planarizer

The checked cell inventory is folded into one numeric rotation/pairing
table. All crossing blocks precede the marked prism blocks, each in
source cell order. The resulting code is the literal numbered disjoint
sum of those fixed maps. The seven-family request packet and per-block
offsets are retained for later physical joins. This module does not
perform any join or claim planarity or a colouring count for the joined
grid.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalDisjointTablesProgram

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Source
open Undec.Core.Holant.Complexity.Structured
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHalfMatrixGlueSchedule
open NumberedThreeColouringPhysicalCellTablesProgram
open Potts

set_option maxRecDepth 8192

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Rows" => prodBitEncoding NL NL
local notation "Cell" => prodBitEncoding N N
local notation "CellRows" => prodBitEncoding Cell Rows
local notation "CellRowsList" => listBitEncoding CellRows
local notation "Packet" => prodBitEncoding CellRowsList CellRowsList
local notation "RowsList" => listBitEncoding Rows
private abbrev IndexedCellRows := prodBitEncoding N CellRows
local notation "OffsetRow" => prodBitEncoding Cell N
local notation "OffsetRows" => listBitEncoding OffsetRow
local notation "OffsetPacket" => prodBitEncoding OffsetRows OffsetRows
local notation "Mark" => prodBitEncoding Cell boolBitEncoding
local notation "Marks" => listBitEncoding Mark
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
abbrev PreparationEncoding :=
  prodBitEncoding
    (prodBitEncoding FullResourceEncoding Packet)
    (prodBitEncoding OffsetPacket Rows)

/-- Zero darts supply a uniform initial accumulator even when the
source graph has fewer than two vertices and no half-matrix cells. -/
def emptyBlockCode : MapCode :=
  ⟨0, id, id⟩

@[simp] theorem rawPottsTables_emptyBlockCode :
    rawPottsTables emptyBlockCode = ([], []) := by
  rfl

/-- The exact component order used by the public numeric fold. -/
def cellBlockCodes (requests : List ((ℕ × ℕ) × Bool)) :
    List MapCode :=
  requests.map (fun _ => booleanCrossGuardedCode) ++
    (requests.filter fun request => request.2).map
      (fun _ => prismPhysicalFullCode)

def literalCellForestCode (requests : List ((ℕ × ℕ) × Bool)) :
    MapCode :=
  disjointSumList emptyBlockCode (cellBlockCodes requests)

theorem emptyBlockCode_isPlanar : emptyBlockCode.IsPlanar := by decide

theorem cellBlockCodes_all_isPlanar
    (requests : List ((ℕ × ℕ) × Bool)) :
    ∀ code ∈ cellBlockCodes requests, code.IsPlanar := by
  intro code hcode
  have hcross : booleanCrossGuardedCode.IsPlanar :=
    (booleanCrossGuardedCode.isPlanar_iff_isPlane_of_connected
      booleanCrossGuardedCode_isPlane.2.2.1
      booleanCrossGuardedCode_isPlane.2.1).mpr
        booleanCrossGuardedCode_isPlane
  have hprism : prismPhysicalFullCode.IsPlanar :=
    (prismPhysicalFullCode.isPlanar_iff_isPlane_of_connected
      prismPhysicalFullCode_isPlane.2.2.1
      prismPhysicalFullCode_isPlane.2.1).mpr
        prismPhysicalFullCode_isPlane
  simp only [cellBlockCodes, List.mem_append, List.mem_map] at hcode
  rcases hcode with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact hcross
  · exact hprism

/-- Before any requested joins, the literal physical block forest is
planar componentwise, including the empty-grid case. -/
theorem literalCellForestCode_isPlanar
    (requests : List ((ℕ × ℕ) × Bool)) :
    (literalCellForestCode requests).IsPlanar := by
  exact disjointSumList_isPlanar emptyBlockCode
    (cellBlockCodes requests) emptyBlockCode_isPlanar
    (cellBlockCodes_all_isPlanar requests)

def literalCellForestInput
    (requests : List ((ℕ × ℕ) × Bool)) :
    FixedPlanarPottsForestInput (literalCellForestCode requests).dartCount :=
  ⟨(literalCellForestCode requests).rotation,
    (literalCellForestCode requests).pairing,
      literalCellForestCode_isPlanar requests⟩

@[simp] theorem literalCellForestInput_toCode
    (requests : List ((ℕ × ℕ) × Bool)) :
    (literalCellForestInput requests).toCode =
      literalCellForestCode requests := rfl

/-- Strip coordinates but retain complete rotation and pairing rows
in the same block order as cellBlockCodes. -/
def packetBlockRows (packet : PhysicalCellTablePacket) :
    List (List ℕ × List ℕ) :=
  packet.1.map Prod.snd ++ packet.2.map Prod.snd

theorem packetBlockRows_cellTables
    (requests : List ((ℕ × ℕ) × Bool)) :
    packetBlockRows (cellTables requests) =
      (cellBlockCodes requests).map rawPottsTables := by
  have hcross :
      guardedCrossingTables =
        rawPottsTables booleanCrossGuardedCode := rfl
  have hprism :
      fullPrismTables =
        rawPottsTables prismPhysicalFullCode := rfl
  simp [packetBlockRows, cellTables, cellBlockCodes,
    List.map_map, Function.comp_def, hcross, hprism]

private noncomputable def packetCrossingRowsProgram :
    Program PhysicalCellTablePacket
      (List (List ℕ × List ℕ)) Packet RowsList :=
  (mapFramedList (projectSecond Cell Rows)).comp
    (projectFirst CellRowsList CellRowsList)

private noncomputable def packetPrismRowsProgram :
    Program PhysicalCellTablePacket
      (List (List ℕ × List ℕ)) Packet RowsList :=
  (mapFramedList (projectSecond Cell Rows)).comp
    (projectSecond CellRowsList CellRowsList)

@[no_expose]
noncomputable def packetBlockRowsProgram :
    Program PhysicalCellTablePacket
      (List (List ℕ × List ℕ)) Packet RowsList :=
  (appendFramedList Rows).comp
    (packetCrossingRowsProgram.fanout packetPrismRowsProgram)

@[simp] theorem packetBlockRowsProgram_run
    (packet : PhysicalCellTablePacket) :
    packetBlockRowsProgram.run packet = packetBlockRows packet := by
  have hrow : (projectSecond Cell Rows).run =
      (Prod.snd : (ℕ × ℕ) × (List ℕ × List ℕ) →
        List ℕ × List ℕ) := rfl
  simp [packetBlockRowsProgram, packetBlockRows,
    packetCrossingRowsProgram, packetPrismRowsProgram,
    hrow]

/-- The existing source-paid capped fold shifts every successor by
the preceding block's dart count and concatenates the two rows. -/
noncomputable def packetDisjointTablesProgram :
    Program PhysicalCellTablePacket
      (List ℕ × List ℕ) Packet Rows := by
  let initial : Program PhysicalCellTablePacket
      (List ℕ × List ℕ) Packet Rows :=
    constant Packet Rows ([], [])
  exact disjointSumListCappedTablesProgram.comp
    (initial.fanout packetBlockRowsProgram)

theorem packetDisjointTablesProgram_fixed
    (requests : List ((ℕ × ℕ) × Bool)) :
    packetDisjointTablesProgram.run (cellTables requests) =
      rawPottsTables (literalCellForestCode requests) := by
  simp only [packetDisjointTablesProgram, Program.comp_run,
    Program.fanout_run, constant_run,
    packetBlockRowsProgram_run,
    packetBlockRows_cellTables, literalCellForestCode]
  simpa only [rawPottsTables_emptyBlockCode] using
    disjointSumListCappedTablesProgram_correct
      emptyBlockCode (cellBlockCodes requests)

/-- The start position of every physical block in the literal
disjoint sum. Crossing offsets use 740 darts per preceding crossing;
marked prisms start after every crossing and use 330 darts each. -/
abbrev BlockOffsets :=
  List ((ℕ × ℕ) × ℕ) × List ((ℕ × ℕ) × ℕ)

def packetBlockOffsets (packet : PhysicalCellTablePacket) :
    BlockOffsets :=
  (packet.1.mapIdx fun index entry =>
      (entry.1, 740 * index),
    packet.2.mapIdx fun index entry =>
      (entry.1, 740 * packet.1.length + 330 * index))

private noncomputable def crossingOffsetEntryProgram :
    Program (ℕ × ((ℕ × ℕ) × (List ℕ × List ℕ)))
      ((ℕ × ℕ) × ℕ) IndexedCellRows OffsetRow := by
  let indexed := projectSecond N CellRows
  let cell := (projectFirst Cell Rows).comp indexed
  let index := projectFirst N CellRows
  let offset := multiplication.comp
    ((constant IndexedCellRows N 740).fanout index)
  exact cell.fanout offset

private theorem crossingOffsetEntryProgram_run
    (index : ℕ)
    (entry : (ℕ × ℕ) × (List ℕ × List ℕ)) :
    crossingOffsetEntryProgram.run (index, entry) =
      (entry.1, 740 * index) := by
  simp [crossingOffsetEntryProgram]

private noncomputable def crossingOffsetsProgram :
    Program (List ((ℕ × ℕ) × (List ℕ × List ℕ)))
      (List ((ℕ × ℕ) × ℕ)) CellRowsList OffsetRows :=
  (mapFramedList crossingOffsetEntryProgram).comp
    (enumerateFramedList CellRows)

private theorem crossingOffsetsProgram_run
    (entries : List ((ℕ × ℕ) × (List ℕ × List ℕ))) :
    crossingOffsetsProgram.run entries =
      entries.mapIdx fun index entry =>
        (entry.1, 740 * index) := by
  have hentry : crossingOffsetEntryProgram.run =
      (fun indexed => (indexed.2.1, 740 * indexed.1)) := by
    funext ⟨index, entry⟩
    exact crossingOffsetEntryProgram_run index entry
  simp [crossingOffsetsProgram, hentry]
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    simp

private noncomputable def prismOffsetEntryProgram :
    Program (ℕ × (ℕ × ((ℕ × ℕ) × (List ℕ × List ℕ))))
      ((ℕ × ℕ) × ℕ)
      (prodBitEncoding N IndexedCellRows) OffsetRow := by
  let indexed := projectSecond N IndexedCellRows
  let cell := (projectFirst Cell Rows).comp
    ((projectSecond N CellRows).comp indexed)
  let index := (projectFirst N CellRows).comp indexed
  let base := projectFirst N IndexedCellRows
  let extra := multiplication.comp
    ((constant (prodBitEncoding N IndexedCellRows) N 330).fanout
      index)
  let offset := add.comp (base.fanout extra)
  exact cell.fanout offset

private theorem prismOffsetEntryProgram_run
    (base index : ℕ)
    (entry : (ℕ × ℕ) × (List ℕ × List ℕ)) :
    prismOffsetEntryProgram.run (base, (index, entry)) =
      (entry.1, base + 330 * index) := by
  simp [prismOffsetEntryProgram]

private noncomputable def prismOffsetsProgram :
    Program (ℕ × List ((ℕ × ℕ) × (List ℕ × List ℕ)))
      (List ((ℕ × ℕ) × ℕ))
      (prodBitEncoding N CellRowsList) OffsetRows := by
  let base := projectFirst N CellRowsList
  let entries := projectSecond N CellRowsList
  let indexed := (enumerateFramedList CellRows).comp entries
  exact (retainedWordRow prismOffsetEntryProgram).comp
    (base.fanout indexed)

private theorem prismOffsetsProgram_run
    (base : ℕ)
    (entries : List ((ℕ × ℕ) × (List ℕ × List ℕ))) :
    prismOffsetsProgram.run (base, entries) =
      entries.mapIdx fun index entry =>
        (entry.1, base + 330 * index) := by
  have hentry : prismOffsetEntryProgram.run =
      (fun input => (input.2.2.1,
        input.1 + 330 * input.2.1)) := by
    funext ⟨base, index, entry⟩
    exact prismOffsetEntryProgram_run base index entry
  simp [prismOffsetsProgram, hentry]
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    simp

private noncomputable def packetCrossingOffsetProgram :
    Program PhysicalCellTablePacket
      (List ((ℕ × ℕ) × ℕ)) Packet OffsetRows :=
  crossingOffsetsProgram.comp
    (projectFirst CellRowsList CellRowsList)

private noncomputable def packetPrismOffsetProgram :
    Program PhysicalCellTablePacket
      (List ((ℕ × ℕ) × ℕ)) Packet OffsetRows := by
  let crossings := projectFirst CellRowsList CellRowsList
  let prisms := projectSecond CellRowsList CellRowsList
  let crossingCount := (lengthFramedList CellRows).comp crossings
  let base := multiplication.comp
    ((constant Packet N 740).fanout crossingCount)
  exact prismOffsetsProgram.comp (base.fanout prisms)

/-- Source-paid printer for every numbered block's offset. -/
@[no_expose]
noncomputable def packetBlockOffsetsProgram :
    Program PhysicalCellTablePacket BlockOffsets
      Packet OffsetPacket :=
  packetCrossingOffsetProgram.fanout packetPrismOffsetProgram

@[simp] theorem packetBlockOffsetsProgram_run
    (packet : PhysicalCellTablePacket) :
    packetBlockOffsetsProgram.run packet =
      packetBlockOffsets packet := by
  simp [packetBlockOffsetsProgram, packetBlockOffsets,
    packetCrossingOffsetProgram, packetPrismOffsetProgram,
    crossingOffsetsProgram_run, prismOffsetsProgram_run]

/-- Both offset lists have exactly one entry per printed fixed block. -/
theorem packetBlockOffsets_lengths
    (packet : PhysicalCellTablePacket) :
    (packetBlockOffsets packet).1.length = packet.1.length ∧
      (packetBlockOffsets packet).2.length = packet.2.length := by
  simp [packetBlockOffsets]

/-- A crossing's entire nominal 740-dart interval lies inside the
total disjoint block budget. On the fixed cell inventory these are
the actual dart intervals of the literal map sum. -/
theorem packetBlockOffsets_crossing_interval
    (packet : PhysicalCellTablePacket)
    (entry : (ℕ × ℕ) × ℕ)
    (hentry : entry ∈ (packetBlockOffsets packet).1) :
    entry.2 + 740 ≤ printedDartBudget packet := by
  change entry ∈
    packet.1.mapIdx (fun index row => (row.1, 740 * index)) at hentry
  obtain ⟨index, hindex, heq⟩ := List.exists_of_mem_mapIdx hentry
  have hoffset : entry.2 = 740 * index := by
    exact (congrArg Prod.snd heq).symm
  unfold printedDartBudget
  omega

/-- The marked prism intervals start after all crossing blocks. -/
theorem packetBlockOffsets_prism_interval
    (packet : PhysicalCellTablePacket)
    (entry : (ℕ × ℕ) × ℕ)
    (hentry : entry ∈ (packetBlockOffsets packet).2) :
    entry.2 + 330 ≤ printedDartBudget packet := by
  change entry ∈
    packet.2.mapIdx (fun index row =>
      (row.1, 740 * packet.1.length + 330 * index)) at hentry
  obtain ⟨index, hindex, heq⟩ := List.exists_of_mem_mapIdx hentry
  have hoffset :
      entry.2 = 740 * packet.1.length + 330 * index := by
    exact (congrArg Prod.snd heq).symm
  unfold printedDartBudget
  omega

/-- The official graph source word pays for the complete disjoint
table, the exact offsets, and the original seven-family request
packet. No table is joined at this stage. -/
noncomputable def graphDisjointTablesProgram :=
  packetDisjointTablesProgram.comp graphCellTablesProgram

noncomputable def graphBlockOffsetsProgram :=
  packetBlockOffsetsProgram.comp graphCellTablesProgram

noncomputable def graphDisjointPreparationProgram :=
  graphPhysicalPreparationProgram.fanout
    (graphBlockOffsetsProgram.fanout graphDisjointTablesProgram)

@[simp] theorem graphDisjointTablesProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphDisjointTablesProgram.run graph =
      packetDisjointTablesProgram.run (graphCellTables graph) := by
  simp [graphDisjointTablesProgram]

@[simp] theorem graphBlockOffsetsProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphBlockOffsetsProgram.run graph =
      packetBlockOffsets (graphCellTables graph) := by
  simp [graphBlockOffsetsProgram]

@[simp] theorem graphDisjointPreparationProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphDisjointPreparationProgram.run graph =
      ((fullGridResources graph, graphCellTables graph),
        (packetBlockOffsets (graphCellTables graph),
          packetDisjointTablesProgram.run (graphCellTables graph))) := by
  simp [graphDisjointPreparationProgram]

theorem graphDisjointPreparationProgram_tables
    (graph : NumberedThreeColouringGraph) :
    (graphDisjointPreparationProgram.run graph).2.2 =
      graphDisjointTablesProgram.run graph := by
  rfl

theorem graphDisjointPreparation_polytime :
    Undec.Core.Holant.Complexity.PolytimeComputable
      numberedThreeColouringBitEncoding PreparationEncoding
      graphDisjointPreparationProgram.run :=
  graphDisjointPreparationProgram.polytime

theorem graphDisjointPreparation_outputSize :
    Undec.Core.Holant.Complexity.PolynomialOutputSize
      numberedThreeColouringBitEncoding PreparationEncoding
      graphDisjointPreparationProgram.run :=
  graphDisjointPreparationProgram.outputSize

/-- The complete numeric output is literally the two successor rows
of the disjoint sum of exactly the fixed blocks named by the checked
graph schedule. -/
theorem graphDisjointTablesProgram_literal
    (graph : NumberedThreeColouringGraph) :
    graphDisjointTablesProgram.run graph =
      rawPottsTables
        (literalCellForestCode
          (graphHalfMatrixScheduleProgram.run graph)) := by
  rw [graphDisjointTablesProgram_run]
  change packetDisjointTablesProgram.run
    (cellTables (graphHalfMatrixScheduleProgram.run graph)) = _
  exact packetDisjointTablesProgram_fixed _

/-- The zero-dart seed contributes no physical darts. -/
theorem literalCellForestCode_dartCount
    (requests : List ((ℕ × ℕ) × Bool)) :
    (literalCellForestCode requests).dartCount =
      printedDartBudget (cellTables requests) := by
  rw [literalCellForestCode, disjointSumList_dartCount]
  simp [cellBlockCodes, emptyBlockCode, printedDartBudget,
    cellTables, List.map_append,
    booleanCrossGuardedCode_dartCount,
    prismPhysicalFullCode_dartCount]
  omega

theorem graphDisjointTablesProgram_rotation_length
    (graph : NumberedThreeColouringGraph) :
    (graphDisjointTablesProgram.run graph).1.length =
      printedDartBudget (graphCellTables graph) := by
  rw [graphDisjointTablesProgram_literal]
  simp only [rawPottsTables, List.length_ofFn]
  exact literalCellForestCode_dartCount _

theorem graphDisjointTablesProgram_pairing_length
    (graph : NumberedThreeColouringGraph) :
    (graphDisjointTablesProgram.run graph).2.length =
      printedDartBudget (graphCellTables graph) := by
  rw [graphDisjointTablesProgram_literal]
  simp only [rawPottsTables, List.length_ofFn]
  exact literalCellForestCode_dartCount _

theorem graphDisjointTablesProgram_sourcePaidDartBound
    (graph : NumberedThreeColouringGraph) :
    (graphDisjointTablesProgram.run graph).1.length ≤
      1070 * (graph.encode.length * graph.encode.length) := by
  rw [graphDisjointTablesProgram_rotation_length]
  exact graphCellTables_sourcePaidDartBudget graph

theorem graphDisjointTablesProgram_sourcePaidEntryBound
    (graph : NumberedThreeColouringGraph) :
    (graphDisjointTablesProgram.run graph).1.length +
      (graphDisjointTablesProgram.run graph).2.length ≤
        2140 * (graph.encode.length * graph.encode.length) := by
  rw [graphDisjointTablesProgram_rotation_length,
    graphDisjointTablesProgram_pairing_length]
  have h := graphCellTables_sourcePaidDartBudget graph
  omega

theorem graphBlockOffsetsProgram_recordCount_le
    (graph : NumberedThreeColouringGraph) :
    (graphBlockOffsetsProgram.run graph).1.length +
      (graphBlockOffsetsProgram.run graph).2.length ≤
        2 * (graph.vertexCount * graph.vertexCount) := by
  rw [graphBlockOffsetsProgram_run]
  obtain ⟨hc, hp⟩ :=
    packetBlockOffsets_lengths (graphCellTables graph)
  have hcross := graphCellTables_crossing_length_le_square graph
  have hprism := graphCellTables_prism_length_le_square graph
  omega

theorem graphBlockOffsetsProgram_crossing_sourceBound
    (graph : NumberedThreeColouringGraph)
    (entry : (ℕ × ℕ) × ℕ)
    (hentry : entry ∈ (graphBlockOffsetsProgram.run graph).1) :
    entry.2 + 740 ≤
      1070 * (graph.encode.length * graph.encode.length) := by
  rw [graphBlockOffsetsProgram_run] at hentry
  exact (packetBlockOffsets_crossing_interval
    (graphCellTables graph) entry hentry).trans
      (graphCellTables_sourcePaidDartBudget graph)

theorem graphBlockOffsetsProgram_prism_sourceBound
    (graph : NumberedThreeColouringGraph)
    (entry : (ℕ × ℕ) × ℕ)
    (hentry : entry ∈ (graphBlockOffsetsProgram.run graph).2) :
    entry.2 + 330 ≤
      1070 * (graph.encode.length * graph.encode.length) := by
  rw [graphBlockOffsetsProgram_run] at hentry
  exact (packetBlockOffsets_prism_interval
    (graphCellTables graph) entry hentry).trans
      (graphCellTables_sourcePaidDartBudget graph)

end Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalDisjointTablesProgram
