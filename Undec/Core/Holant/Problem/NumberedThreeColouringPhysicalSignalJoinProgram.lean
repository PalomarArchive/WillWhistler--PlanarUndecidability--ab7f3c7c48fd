module

public import Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalDisjointTablesProgram
public import Undec.Core.Holant.Problem.PlanarPottsVertexCornerWordProgram
public import Undec.Core.Holant.Complexity.Structured.Natural
public import Undec.Core.Holant.Complexity.Structured.Finite
public import Undec.Core.Holant.Complexity.Structured.FramedListLookup
public import Undec.Core.Holant.Source.MapVertexCornerJoinPlanarTrace
public import Mathlib.Tactic

/-!
# One numbered signal join between adjacent physical crossing blocks

The four guarded-crossing signal darts are west 18, north 170, east
322, south 474. A south request joins their exterior predecessor
corners 476 and 172; an east request joins predecessors 324 and 20.
The input carries the checked source coordinates, their offset rows,
and the disjoint numeric tables. A standard-TM2 table updater performs
one literal vertex-corner surgery. This is a numeric operation; its
planarity needs a separate geometric certificate.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinProgram

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Source
open Undec.Core.Holant.Complexity.Structured
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHalfMatrixGlueSchedule
open NumberedThreeColouringPhysicalCellTablesProgram
open NumberedThreeColouringPhysicalDisjointTablesProgram
open Potts

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Rows" => prodBitEncoding NL NL
local notation "Cell" => prodBitEncoding N N
local notation "OffsetRow" => prodBitEncoding Cell N
local notation "OffsetPair" => prodBitEncoding OffsetRow OffsetRow
local notation "OffsetRows" => listBitEncoding OffsetRow
local notation "Sites" => prodBitEncoding N N
local notation "Source" => prodBitEncoding boolBitEncoding
  (prodBitEncoding OffsetPair Rows)

theorem guardedCrossing_signalPorts :
    (booleanCrossGuardedSignalPort 0).val = 18 ∧
    (booleanCrossGuardedSignalPort 1).val = 170 ∧
    (booleanCrossGuardedSignalPort 2).val = 322 ∧
    (booleanCrossGuardedSignalPort 3).val = 474 := by
  decide

/-- Literal exterior predecessor corners for west, north, east and
south. Their rotation successors are the four signal darts. Using
these corners makes the numeric writer agree with the certified
two-crossing face route. -/
def guardedCrossing_signalPredecessor : Fin 4 → Fin 740 :=
  ![20, 172, 324, 476]

theorem guardedCrossing_signalPredecessor_rotation
    (side : Fin 4) :
    booleanCrossGuardedCode.rotation
      (guardedCrossing_signalPredecessor side) =
        booleanCrossGuardedSignalPort side := by
  fin_cases side <;> rfl

/-- true means a south request; false means an east request. -/
def localSignalSites (south : Bool) : ℕ × ℕ :=
  if south then
    ((guardedCrossing_signalPredecessor 3).val,
      (guardedCrossing_signalPredecessor 1).val)
  else
    ((guardedCrossing_signalPredecessor 2).val,
      (guardedCrossing_signalPredecessor 0).val)

theorem localSignalSites_south :
    localSignalSites true = (476, 172) := by
  decide

theorem localSignalSites_east :
    localSignalSites false = (324, 20) := by
  decide

/-- Translate the two local exterior signal corners by the checked block
starts. Each selected number is a dart of the initial disjoint sum
once the offset rows are checked against the graph inventory. -/
def globalSignalSites (south : Bool)
    (first second : (ℕ × ℕ) × ℕ) : ℕ × ℕ :=
  (first.2 + (localSignalSites south).1,
    second.2 + (localSignalSites south).2)

def oneSignalJoinTables (south : Bool)
    (first second : (ℕ × ℕ) × ℕ)
    (tables : List ℕ × List ℕ) :
    List ℕ × List ℕ :=
  joinVertexNumericTables
    (globalSignalSites south first second).1
    (globalSignalSites south first second).2 tables

private noncomputable def localSignalSitesProgram :
    Program Bool (ℕ × ℕ) boolBitEncoding Sites :=
  ofFiniteDomain boolBitEncoding Sites localSignalSites

private noncomputable def directionProgram :
    Program (Bool ×
      (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) ×
        (List ℕ × List ℕ))
      Bool Source boolBitEncoding :=
  projectFirst boolBitEncoding
    (prodBitEncoding OffsetPair Rows)

private noncomputable def offsetPairProgram :
    Program (Bool ×
      (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) ×
        (List ℕ × List ℕ))
      (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ))
      Source OffsetPair :=
  (projectFirst OffsetPair Rows).comp
    (projectSecond boolBitEncoding
      (prodBitEncoding OffsetPair Rows))

private noncomputable def firstOffsetProgram :
    Program (Bool ×
      (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) ×
        (List ℕ × List ℕ))
      ℕ Source N :=
  (projectSecond Cell N).comp
    ((projectFirst OffsetRow OffsetRow).comp offsetPairProgram)

private noncomputable def secondOffsetProgram :
    Program (Bool ×
      (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) ×
        (List ℕ × List ℕ))
      ℕ Source N :=
  (projectSecond Cell N).comp
    ((projectSecond OffsetRow OffsetRow).comp offsetPairProgram)

private noncomputable def localFirstProgram :
    Program (Bool ×
      (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) ×
        (List ℕ × List ℕ))
      ℕ Source N :=
  (projectFirst N N).comp
    (localSignalSitesProgram.comp directionProgram)

private noncomputable def localSecondProgram :
    Program (Bool ×
      (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) ×
        (List ℕ × List ℕ))
      ℕ Source N :=
  (projectSecond N N).comp
    (localSignalSitesProgram.comp directionProgram)

private noncomputable def globalSitesProgram :
    Program (Bool ×
      (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) ×
        (List ℕ × List ℕ))
      (ℕ × ℕ) Source Sites :=
  (add.comp (firstOffsetProgram.fanout localFirstProgram)).fanout
    (add.comp (secondOffsetProgram.fanout localSecondProgram))

private noncomputable def tablesProgram :
    Program (Bool ×
      (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) ×
        (List ℕ × List ℕ))
      (List ℕ × List ℕ) Source Rows :=
  (projectSecond OffsetPair Rows).comp
    (projectSecond boolBitEncoding
      (prodBitEncoding OffsetPair Rows))

@[simp] private theorem globalSitesProgram_run
    (south : Bool)
    (first second : (ℕ × ℕ) × ℕ)
    (tables : List ℕ × List ℕ) :
    globalSitesProgram.run (south, ((first, second), tables)) =
      globalSignalSites south first second := by
  simp [globalSitesProgram, globalSignalSites,
    firstOffsetProgram, secondOffsetProgram,
    localFirstProgram, localSecondProgram,
    localSignalSitesProgram, directionProgram,
    offsetPairProgram]

/-- Source-paid numeric table update for one supplied south/east
request and its two selected physical block offset rows. -/
@[no_expose]
noncomputable def oneSignalJoinTablesProgram :
    Program (Bool ×
      (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) ×
        (List ℕ × List ℕ))
      (List ℕ × List ℕ) Source Rows :=
  joinVertexTables.comp (globalSitesProgram.fanout tablesProgram)

@[simp] theorem oneSignalJoinTablesProgram_run
    (south : Bool)
    (first second : (ℕ × ℕ) × ℕ)
    (tables : List ℕ × List ℕ) :
    oneSignalJoinTablesProgram.run
      (south, ((first, second), tables)) =
        oneSignalJoinTables south first second tables := by
  simp [oneSignalJoinTablesProgram, oneSignalJoinTables,
    globalSignalSites, globalSitesProgram, tablesProgram,
    firstOffsetProgram, secondOffsetProgram,
    localFirstProgram, localSecondProgram,
    localSignalSitesProgram, directionProgram,
    offsetPairProgram]

/-- The request must occur in the corresponding checked south/east
family, and both coordinate-offset records must occur in the
crossing-block offset list printed from the same graph. These are
combinatorial and numeric checks, not a face certificate. -/
def CheckedSignalRequest (graph : NumberedThreeColouringGraph)
    (south : Bool) (first second : (ℕ × ℕ) × ℕ) : Prop :=
  (if south then
      (first.1, second.1) ∈ southJoins graph.vertexCount
    else
      (first.1, second.1) ∈ eastJoins graph.vertexCount) ∧
    first ∈ (graphBlockOffsetsProgram.run graph).1 ∧
    second ∈ (graphBlockOffsetsProgram.run graph).1

private theorem emptyBlockCode_wellFormed :
    emptyBlockCode.WellFormed := by
  decide

private theorem disjointSumList_wellFormed
    (head : MapCode) (tail : List MapCode)
    (hhead : head.WellFormed)
    (htail : ∀ code ∈ tail, code.WellFormed) :
    (disjointSumList head tail).WellFormed := by
  unfold disjointSumList
  induction tail generalizing head with
  | nil => simpa using hhead
  | cons next rest ih =>
      simp only [List.foldl_cons]
      apply ih
      · exact head.disjointSum_wellFormed next hhead
          (htail next (by simp))
      · intro code hmem
        exact htail code (by simp [hmem])

private theorem cellBlockCodes_wellFormed
    (requests : List ((ℕ × ℕ) × Bool))
    (code : MapCode) (hcode : code ∈ cellBlockCodes requests) :
    code.WellFormed := by
  unfold cellBlockCodes at hcode
  rw [List.mem_append] at hcode
  rcases hcode with hcross | hprism
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hcross
    exact booleanCrossGuardedCode_isPlane.1
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hprism
    exact prismPhysicalFullCode_isPlane.1

theorem literalCellForestCode_wellFormed
    (requests : List ((ℕ × ℕ) × Bool)) :
    (literalCellForestCode requests).WellFormed := by
  exact disjointSumList_wellFormed emptyBlockCode
    (cellBlockCodes requests) emptyBlockCode_wellFormed
      (cellBlockCodes_wellFormed requests)

private theorem crossingOffset_multiple
    (packet : PhysicalCellTablePacket)
    (entry : (ℕ × ℕ) × ℕ)
    (hentry : entry ∈ (packetBlockOffsets packet).1) :
    ∃ index : ℕ, entry.2 = 740 * index := by
  change entry ∈
    packet.1.mapIdx (fun index row => (row.1, 740 * index)) at hentry
  obtain ⟨index, _, heq⟩ := List.exists_of_mem_mapIdx hentry
  exact ⟨index, (congrArg Prod.snd heq).symm⟩

private theorem globalSignalSites_distinct
    (south : Bool)
    (packet : PhysicalCellTablePacket)
    (first second : (ℕ × ℕ) × ℕ)
    (hfirst : first ∈ (packetBlockOffsets packet).1)
    (hsecond : second ∈ (packetBlockOffsets packet).1) :
    (globalSignalSites south first second).1 ≠
      (globalSignalSites south first second).2 := by
  obtain ⟨i, hi⟩ := crossingOffset_multiple packet first hfirst
  obtain ⟨j, hj⟩ := crossingOffset_multiple packet second hsecond
  cases south
  · simp [globalSignalSites, localSignalSites_east, hi, hj]
    omega
  · simp [globalSignalSites, localSignalSites_south, hi, hj]
    omega

/-- The checked numeric join is exactly one literal
`MapCode.joinVertexCorners` of the full disjoint forest. Its two
sites are the indicated numbered predecessor corners in the two certified
740-dart intervals. No planarity conclusion is drawn. -/
theorem oneSignalJoinTablesProgram_literal
    (graph : NumberedThreeColouringGraph)
    (south : Bool) (first second : (ℕ × ℕ) × ℕ)
    (hchecked : CheckedSignalRequest graph south first second) :
    ∃ firstDart secondDart :
        Fin (literalCellForestCode
          (graphHalfMatrixScheduleProgram.run graph)).dartCount,
      firstDart.val = (globalSignalSites south first second).1 ∧
      secondDart.val = (globalSignalSites south first second).2 ∧
      firstDart ≠ secondDart ∧
      oneSignalJoinTablesProgram.run
          (south, ((first, second),
            graphDisjointTablesProgram.run graph)) =
        rawPottsTables
          ((literalCellForestCode
            (graphHalfMatrixScheduleProgram.run graph)).joinVertexCorners
              firstDart secondDart) := by
  let requests := graphHalfMatrixScheduleProgram.run graph
  let packet := graphCellTables graph
  let code := literalCellForestCode requests
  have hfirst : first ∈ (packetBlockOffsets packet).1 := by
    simpa [packet] using hchecked.2.1
  have hsecond : second ∈ (packetBlockOffsets packet).1 := by
    simpa [packet] using hchecked.2.2
  have hfirstInterval :=
    packetBlockOffsets_crossing_interval packet first hfirst
  have hsecondInterval :=
    packetBlockOffsets_crossing_interval packet second hsecond
  have hcount : code.dartCount = printedDartBudget packet := by
    simpa [code, packet, requests, graphCellTables] using
      literalCellForestCode_dartCount requests
  have hfirstBound :
      (globalSignalSites south first second).1 < code.dartCount := by
    cases south <;>
      simp [globalSignalSites, localSignalSites_east,
        localSignalSites_south] <;>
      omega
  have hsecondBound :
      (globalSignalSites south first second).2 < code.dartCount := by
    cases south <;>
      simp [globalSignalSites, localSignalSites_east,
        localSignalSites_south] <;>
      omega
  let firstDart : Fin code.dartCount :=
    ⟨(globalSignalSites south first second).1, hfirstBound⟩
  let secondDart : Fin code.dartCount :=
    ⟨(globalSignalSites south first second).2, hsecondBound⟩
  have hdistinct : firstDart ≠ secondDart := by
    intro heq
    exact globalSignalSites_distinct south packet first second
      hfirst hsecond (congrArg Fin.val heq)
  refine ⟨firstDart, secondDart, rfl, rfl, hdistinct, ?_⟩
  rw [oneSignalJoinTablesProgram_run,
    graphDisjointTablesProgram_literal]
  change joinVertexNumericTables firstDart.val secondDart.val
    (rawPottsTables code) =
      rawPottsTables (code.joinVertexCorners
        firstDart secondDart)
  exact joinVertexNumericTables_raw code
    (literalCellForestCode_wellFormed requests)
      firstDart secondDart hdistinct

/-- Total first-match lookup of a coordinate in the checked crossing
offset rows. An invalid coordinate returns a zero row; the theorem
below proves that a valid scheduled coordinate never takes it. -/
def lookupOffsetRow (cell : ℕ × ℕ)
    (rows : List ((ℕ × ℕ) × ℕ)) : (ℕ × ℕ) × ℕ :=
  rows[(rows.map Prod.fst).idxOf cell]?.getD ((0, 0), 0)

noncomputable def lookupOffsetRowProgram :
    Program ((ℕ × ℕ) × List ((ℕ × ℕ) × ℕ))
      ((ℕ × ℕ) × ℕ)
      (prodBitEncoding Cell OffsetRows) OffsetRow := by
  let target := projectFirst Cell OffsetRows
  let rows := projectSecond Cell OffsetRows
  let keys := (mapFramedList (projectFirst Cell N)).comp rows
  exact (firstValueForKey Cell OffsetRow ((0, 0), 0)).comp
    (target.fanout (keys.fanout rows))

@[simp] theorem lookupOffsetRowProgram_run
    (cell : ℕ × ℕ) (rows : List ((ℕ × ℕ) × ℕ)) :
    lookupOffsetRowProgram.run (cell, rows) =
      lookupOffsetRow cell rows := by
  have hkey : (projectFirst Cell N).run =
      (Prod.fst : ((ℕ × ℕ) × ℕ) → (ℕ × ℕ)) := rfl
  simp [lookupOffsetRowProgram, lookupOffsetRow, hkey]

theorem lookupOffsetRow_mem
    (cell : ℕ × ℕ) (rows : List ((ℕ × ℕ) × ℕ))
    (hcell : cell ∈ rows.map Prod.fst) :
    lookupOffsetRow cell rows ∈ rows ∧
      (lookupOffsetRow cell rows).1 = cell := by
  have hget := List.getElem?_idxOf hcell
  cases hrow : rows[(rows.map Prod.fst).idxOf cell]? with
  | none =>
      have hnone :
          (rows.map Prod.fst)[(rows.map Prod.fst).idxOf cell]? =
            none := by
        simp only [List.getElem?_map, hrow, Option.map_none]
      rw [hnone] at hget
      cases hget
  | some row =>
      have hmem : row ∈ rows := List.mem_of_getElem? hrow
      have hkey : row.1 = cell := by
        have hsome : some row.1 = some cell := by
          simpa only [List.getElem?_map, hrow,
            Option.map_some] using hget
        exact Option.some.inj hsome
      simpa [lookupOffsetRow, hrow] using
        (show row ∈ rows ∧ row.1 = cell from ⟨hmem, hkey⟩)

private theorem mapIdx_offsetKeys
    (rows : List ((ℕ × ℕ) × (List ℕ × List ℕ))) :
    (rows.mapIdx fun index row =>
      (row.1, 740 * index)).map Prod.fst =
        rows.map Prod.fst := by
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    simp

/-- Checked offset keys are exactly the lower-triangular cell list,
including empty graphs and all edge-mark patterns. -/
theorem graphBlockOffsets_keys
    (graph : NumberedThreeColouringGraph) :
    ((graphBlockOffsetsProgram.run graph).1.map Prod.fst) =
      halfMatrixCells graph.vertexCount := by
  rw [graphBlockOffsetsProgram_run]
  simp only [packetBlockOffsets, mapIdx_offsetKeys]
  simp [graphCellTables, cellTables,
    graphHalfMatrixScheduleProgram_run, halfMatrixSchedule,
    List.map_map, Function.comp_def]

private theorem requested_cells_mem
    (n : ℕ) (south : Bool)
    (first second : ℕ × ℕ)
    (hrequest : if south then
        (first, second) ∈ southJoins n
      else (first, second) ∈ eastJoins n) :
    first ∈ halfMatrixCells n ∧
      second ∈ halfMatrixCells n := by
  cases south
  · simp only [Bool.false_eq_true, ite_false] at hrequest
    obtain ⟨cell, hcell, hpair⟩ :=
      List.mem_map.mp (show (first, second) ∈
        eastJoins n from hrequest)
    obtain ⟨hvalid, heast⟩ := List.mem_filter.mp hcell
    obtain ⟨hfirst, hsecond⟩ := Prod.mk.inj hpair
    subst first
    subst second
    have hbounds := (halfMatrixCells_mem_iff n cell.1 cell.2).mp hvalid
    refine ⟨hvalid, (halfMatrixCells_mem_iff n
      (east cell).1 (east cell).2).mpr ?_⟩
    simp [east] at heast ⊢
    omega
  · simp only [ite_true] at hrequest
    obtain ⟨cell, hcell, hpair⟩ :=
      List.mem_map.mp (show (first, second) ∈
        southJoins n from hrequest)
    obtain ⟨hvalid, hsouth⟩ := List.mem_filter.mp hcell
    obtain ⟨hfirst, hsecond⟩ := Prod.mk.inj hpair
    subst first
    subst second
    have hbounds := (halfMatrixCells_mem_iff n cell.1 cell.2).mp hvalid
    refine ⟨hvalid, (halfMatrixCells_mem_iff n
      (south cell).1 (south cell).2).mpr ?_⟩
    simp [south] at hsouth ⊢
    omega

local notation "Join" => prodBitEncoding Cell Cell
local notation "Request" => prodBitEncoding boolBitEncoding Join
local notation "Graph" =>
  numberedThreeColouringBitEncoding
local notation "GraphRequest" =>
  prodBitEncoding Graph Request
private abbrev OffsetPacket := prodBitEncoding OffsetRows OffsetRows

/-- The graph plus one proposed south/east coordinate request is a
complete public source for selecting its two physical block rows. -/
noncomputable def graphSignalOffsetRowsProgram :
    Program (NumberedThreeColouringGraph ×
      (Bool × ((ℕ × ℕ) × (ℕ × ℕ))))
      (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ))
      GraphRequest OffsetPair := by
  let graph := projectFirst Graph Request
  let request := projectSecond Graph Request
  let cells := (projectSecond boolBitEncoding Join).comp request
  let first := (projectFirst Cell Cell).comp cells
  let second := (projectSecond Cell Cell).comp cells
  let offsets := (projectFirst OffsetRows OffsetRows).comp
    (graphBlockOffsetsProgram.comp graph)
  exact (lookupOffsetRowProgram.comp
      (first.fanout offsets)).fanout
    (lookupOffsetRowProgram.comp (second.fanout offsets))

@[simp] theorem graphSignalOffsetRowsProgram_run
    (graph : NumberedThreeColouringGraph)
    (south : Bool) (first second : ℕ × ℕ) :
    graphSignalOffsetRowsProgram.run
      (graph, (south, (first, second))) =
      (lookupOffsetRow first
        (graphBlockOffsetsProgram.run graph).1,
       lookupOffsetRow second
        (graphBlockOffsetsProgram.run graph).1) := by
  simp [graphSignalOffsetRowsProgram]

theorem graphSignalOffsetRowsProgram_checked
    (graph : NumberedThreeColouringGraph)
    (south : Bool) (first second : ℕ × ℕ)
    (hrequest : if south then
        (first, second) ∈ southJoins graph.vertexCount
      else (first, second) ∈ eastJoins graph.vertexCount) :
    CheckedSignalRequest graph south
      (graphSignalOffsetRowsProgram.run
        (graph, (south, (first, second)))).1
      (graphSignalOffsetRowsProgram.run
        (graph, (south, (first, second)))).2 := by
  obtain ⟨hfirst, hsecond⟩ :=
    requested_cells_mem graph.vertexCount south first second hrequest
  rw [graphSignalOffsetRowsProgram_run]
  have hfirstKey : first ∈
      ((graphBlockOffsetsProgram.run graph).1.map Prod.fst) := by
    rwa [graphBlockOffsets_keys]
  have hsecondKey : second ∈
      ((graphBlockOffsetsProgram.run graph).1.map Prod.fst) := by
    rwa [graphBlockOffsets_keys]
  obtain ⟨hfirstMem, hfirstCoord⟩ :=
    lookupOffsetRow_mem first
      (graphBlockOffsetsProgram.run graph).1 hfirstKey
  obtain ⟨hsecondMem, hsecondCoord⟩ :=
    lookupOffsetRow_mem second
      (graphBlockOffsetsProgram.run graph).1 hsecondKey
  refine ⟨?_, hfirstMem, hsecondMem⟩
  change (if south then
      ((lookupOffsetRow first
          (graphBlockOffsetsProgram.run graph).1).1,
        (lookupOffsetRow second
          (graphBlockOffsetsProgram.run graph).1).1) ∈
        southJoins graph.vertexCount
    else
      ((lookupOffsetRow first
          (graphBlockOffsetsProgram.run graph).1).1,
        (lookupOffsetRow second
          (graphBlockOffsetsProgram.run graph).1).1) ∈
        eastJoins graph.vertexCount)
  rw [hfirstCoord, hsecondCoord]
  exact hrequest

private noncomputable def graphSignalJoinInputProgram :
    Program (NumberedThreeColouringGraph ×
      (Bool × ((ℕ × ℕ) × (ℕ × ℕ))))
      (Bool ×
        ((((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) ×
          (List ℕ × List ℕ)))
      GraphRequest Source := by
  let graph := projectFirst Graph Request
  let direction := (projectFirst boolBitEncoding Join).comp
    (projectSecond Graph Request)
  let rows := graphDisjointTablesProgram.comp graph
  exact direction.fanout
    (graphSignalOffsetRowsProgram.fanout rows)

@[simp] private theorem graphSignalJoinInputProgram_run
    (graph : NumberedThreeColouringGraph)
    (south : Bool) (first second : ℕ × ℕ) :
    graphSignalJoinInputProgram.run
      (graph, (south, (first, second))) =
      (south,
        (graphSignalOffsetRowsProgram.run
          (graph, (south, (first, second))),
          graphDisjointTablesProgram.run graph)) := by
  simp [graphSignalJoinInputProgram]

/-- Public graph plus one coordinate request prints the two exact
global dart numbers and the two rows after one numeric corner join.
The program is total on malformed requests; its literal-map theorem
is conditional on membership in the checked south/east family. -/
@[no_expose]
noncomputable def graphOneSignalJoinWithSitesProgram :
    Program (NumberedThreeColouringGraph ×
      (Bool × ((ℕ × ℕ) × (ℕ × ℕ))))
      ((ℕ × ℕ) × (List ℕ × List ℕ))
      GraphRequest (prodBitEncoding Sites Rows) :=
  (globalSitesProgram.fanout oneSignalJoinTablesProgram).comp
    graphSignalJoinInputProgram

@[simp] theorem graphOneSignalJoinWithSitesProgram_run
    (graph : NumberedThreeColouringGraph)
    (south : Bool) (first second : ℕ × ℕ) :
    graphOneSignalJoinWithSitesProgram.run
      (graph, (south, (first, second))) =
      let selected := graphSignalOffsetRowsProgram.run
        (graph, (south, (first, second)))
      (globalSignalSites south selected.1 selected.2,
        oneSignalJoinTables south selected.1 selected.2
          (graphDisjointTablesProgram.run graph)) := by
  simp only [graphOneSignalJoinWithSitesProgram,
    Program.comp_run, Program.fanout_run,
    graphSignalJoinInputProgram_run]
  cases hselected :
      graphSignalOffsetRowsProgram.run
        (graph, (south, (first, second))) with
  | mk firstRow secondRow =>
      simp only [globalSitesProgram_run,
        oneSignalJoinTablesProgram_run]

theorem graphOneSignalJoinWithSites_polytime :
    Undec.Core.Holant.Complexity.PolytimeComputable
      GraphRequest (prodBitEncoding Sites Rows)
      graphOneSignalJoinWithSitesProgram.run :=
  graphOneSignalJoinWithSitesProgram.polytime

theorem graphOneSignalJoinWithSites_outputSize :
    Undec.Core.Holant.Complexity.PolynomialOutputSize
      GraphRequest (prodBitEncoding Sites Rows)
      graphOneSignalJoinWithSitesProgram.run :=
  graphOneSignalJoinWithSitesProgram.outputSize

/-- For an actual checked south/east coordinate pair, the public
machine prints the exact sites and exact numeric tables of one
literal `joinVertexCorners`. It does not infer a face or planarity
certificate from adjacency in the request list. -/
theorem graphOneSignalJoinWithSites_literal
    (graph : NumberedThreeColouringGraph)
    (south : Bool) (first second : ℕ × ℕ)
    (hrequest : if south then
        (first, second) ∈ southJoins graph.vertexCount
      else (first, second) ∈ eastJoins graph.vertexCount) :
    ∃ firstDart secondDart :
        Fin (literalCellForestCode
          (graphHalfMatrixScheduleProgram.run graph)).dartCount,
      firstDart ≠ secondDart ∧
      (graphOneSignalJoinWithSitesProgram.run
        (graph, (south, (first, second)))).1 =
          (firstDart.val, secondDart.val) ∧
      (graphOneSignalJoinWithSitesProgram.run
        (graph, (south, (first, second)))).2 =
        rawPottsTables
          ((literalCellForestCode
            (graphHalfMatrixScheduleProgram.run graph)).joinVertexCorners
              firstDart secondDart) := by
  cases hselected :
      graphSignalOffsetRowsProgram.run
        (graph, (south, (first, second))) with
  | mk firstRow secondRow =>
      have hchecked : CheckedSignalRequest graph south
          firstRow secondRow := by
        simpa only [hselected, Prod.fst, Prod.snd] using
          graphSignalOffsetRowsProgram_checked
            graph south first second hrequest
      obtain ⟨firstDart, secondDart, hfirst, hsecond,
        hdistinct, heq⟩ :=
        oneSignalJoinTablesProgram_literal graph south
          firstRow secondRow hchecked
      refine ⟨firstDart, secondDart, hdistinct, ?_, ?_⟩
      · simp only [graphOneSignalJoinWithSitesProgram_run,
          hselected]
        exact Prod.ext hfirst.symm hsecond.symm
      · simp only [graphOneSignalJoinWithSitesProgram_run,
          hselected]
        simpa only [oneSignalJoinTablesProgram_run] using heq

/-- The physical geometry needed for a planar join is an explicit
certificate for the selected two darts. Membership in a south/east
coordinate family supplies no such certificate. -/
def SignalJoinGeometry
    (graph : NumberedThreeColouringGraph)
    (south : Bool) (first second : ℕ × ℕ) : Prop :=
  let code := literalCellForestCode
    (graphHalfMatrixScheduleProgram.run graph)
  ∀ firstDart secondDart : Fin code.dartCount,
    (graphOneSignalJoinWithSitesProgram.run
      (graph, (south, (first, second)))).1 =
        (firstDart.val, secondDart.val) →
    code.CertifiedPlanarCornerJoin
      (code.joinVertexCorners firstDart secondDart)

/-- Once the separate component/face geometry is certified, the
numeric single-join output is the tables of a componentwise planar
map. The starting planar forest is supplied by the previously
proved literal forest input, including its empty case. -/
theorem graphOneSignalJoinWithSites_planar_of_geometry
    (graph : NumberedThreeColouringGraph)
    (south : Bool) (first second : ℕ × ℕ)
    (hrequest : if south then
        (first, second) ∈ southJoins graph.vertexCount
      else (first, second) ∈ eastJoins graph.vertexCount)
    (hgeometry : SignalJoinGeometry graph south first second) :
    ∃ joined : MapCode,
      joined.IsPlanar ∧
      (graphOneSignalJoinWithSitesProgram.run
        (graph, (south, (first, second)))).2 =
          rawPottsTables joined := by
  obtain ⟨firstDart, secondDart, _, hsites, hrows⟩ :=
    graphOneSignalJoinWithSites_literal graph south first second
      hrequest
  let requests := graphHalfMatrixScheduleProgram.run graph
  let before := literalCellForestCode requests
  let joined := before.joinVertexCorners firstDart secondDart
  have hbefore : before.IsPlanar := by
    exact literalCellForestCode_isPlanar requests
  have hcert : before.CertifiedPlanarCornerJoin joined := by
    exact hgeometry firstDart secondDart hsites
  refine ⟨joined, ?_, hrows⟩
  exact MapCode.isPlanar_of_certifiedPlanarCornerJoin
    hbefore hcert

/-- One vertex-corner join changes two rotation entries, not the
number of darts or table entries. The original unary graph word
still pays for both full output rows. -/
theorem graphOneSignalJoinWithSites_sourcePaidEntryBound
    (graph : NumberedThreeColouringGraph)
    (south : Bool) (first second : ℕ × ℕ)
    (hrequest : if south then
        (first, second) ∈ southJoins graph.vertexCount
      else (first, second) ∈ eastJoins graph.vertexCount) :
    (graphOneSignalJoinWithSitesProgram.run
      (graph, (south, (first, second)))).2.1.length +
    (graphOneSignalJoinWithSitesProgram.run
      (graph, (south, (first, second)))).2.2.length ≤
      2140 * (graph.encode.length * graph.encode.length) := by
  obtain ⟨firstDart, secondDart, _, _, hrows⟩ :=
    graphOneSignalJoinWithSites_literal graph south first second
      hrequest
  rw [hrows]
  simp only [rawPottsTables, List.length_ofFn,
    MapCode.joinVertexCorners]
  have hcount := literalCellForestCode_dartCount
    (graphHalfMatrixScheduleProgram.run graph)
  have hbudget : printedDartBudget
      (cellTables (graphHalfMatrixScheduleProgram.run graph)) ≤
      1070 * (graph.encode.length * graph.encode.length) := by
    simpa [graphCellTables] using
      graphCellTables_sourcePaidDartBudget graph
  rw [hcount]
  omega

end Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinProgram
