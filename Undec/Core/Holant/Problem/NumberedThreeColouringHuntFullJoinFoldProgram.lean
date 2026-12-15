module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntSignalJoinFoldProgram
public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntDiagonalTurnSitesProgram
public import Undec.Core.Holant.Complexity.Structured.FramedListAppend
public import Mathlib.Tactic

/-!
# Complete Hunt grid numeric corner-join fold

The source-paid request list performs all south joins, then all east
joins, then all diagonal turns linking each row signal to its column
signal. Every request is an actual dart pair in the initial 64/66-dart
forest. The numeric writer equals the literal fixed-carrier MapCode
fold even before a whole-grid face certificate is supplied.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellTablesProgram

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.Potts
open Undec.Core.Holant.Source
open Undec.Core.Holant.Complexity.Structured
open NumberedThreeColouringHalfMatrixSchedule

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Rows" => prodBitEncoding NL NL
local notation "Sites" => prodBitEncoding N N
local notation "SiteList" => listBitEncoding Sites
local notation "Graph" => numberedThreeColouringBitEncoding

/-- The literal public order of intercell joins and diagonal turns. -/
noncomputable def graphHuntFullSites
    (graph : NumberedThreeColouringGraph) :
    List (ℕ × ℕ) :=
  graphHuntSignalSites graph ++
    graphHuntDiagonalTurnSites graph

noncomputable def graphHuntFullSitesProgram :
    Program NumberedThreeColouringGraph
      (List (ℕ × ℕ)) Graph SiteList :=
  (appendFramedList Sites).comp
    (graphHuntSignalSitesProgram.fanout
      graphHuntDiagonalTurnSitesProgram)

@[simp] theorem graphHuntFullSitesProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphHuntFullSitesProgram.run graph =
      graphHuntFullSites graph := by
  simp [graphHuntFullSitesProgram, graphHuntFullSites]

theorem graphHuntFullSites_polytime :
    Undec.Core.Holant.Complexity.PolytimeComputable
      Graph SiteList graphHuntFullSitesProgram.run :=
  graphHuntFullSitesProgram.polytime

theorem graphHuntFullSites_outputSize :
    Undec.Core.Holant.Complexity.PolynomialOutputSize
      Graph SiteList graphHuntFullSitesProgram.run :=
  graphHuntFullSitesProgram.outputSize

theorem graphHuntFullSites_length_le_square
    (graph : NumberedThreeColouringGraph) :
    (graphHuntFullSites graph).length ≤
      3 * (graph.vertexCount * graph.vertexCount) := by
  have hsignal := graphHuntSignalSites_length_le_square graph
  have hturn := graphHuntDiagonalTurnSites_length_le_square graph
  simp only [graphHuntFullSites, List.length_append]
  calc
    _ ≤ 2 * graph.vertexCount * graph.vertexCount +
        graph.vertexCount * graph.vertexCount :=
      Nat.add_le_add hsignal hturn
    _ = 3 * (graph.vertexCount * graph.vertexCount) := by ring

theorem graphHuntDiagonalTurnSites_dartBounds
    (graph : NumberedThreeColouringGraph)
    (site : ℕ × ℕ)
    (hsite : site ∈ graphHuntDiagonalTurnSites graph) :
    site.1 < (huntCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount ∧
      site.2 < (huntCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount := by
  obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hsite
  exact graphHuntDiagonalTurnSite_dartBounds graph pair hpair

theorem graphHuntFullSites_dartBounds
    (graph : NumberedThreeColouringGraph)
    (site : ℕ × ℕ)
    (hsite : site ∈ graphHuntFullSites graph) :
    site.1 < (huntCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount ∧
      site.2 < (huntCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount := by
  rcases List.mem_append.mp hsite with hsignal | hturn
  · exact graphHuntSignalSites_dartBounds graph site hsignal
  · exact graphHuntDiagonalTurnSites_dartBounds graph site hturn

/-- Proof-only lift of the source-paid numeric sites to the fixed
numbered dart carrier. -/
noncomputable def graphHuntFullTypedSites
    (graph : NumberedThreeColouringGraph) :
    List (Fin (huntCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount ×
      Fin (huntCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount) :=
  (graphHuntFullSites graph).attach.map fun ⟨site, hsite⟩ =>
    (⟨site.1, (graphHuntFullSites_dartBounds graph site hsite).1⟩,
     ⟨site.2, (graphHuntFullSites_dartBounds graph site hsite).2⟩)

theorem graphHuntFullTypedSites_values
    (graph : NumberedThreeColouringGraph) :
    graphHuntFullSites graph =
      (graphHuntFullTypedSites graph).map
        (fun site => (site.1.val, site.2.val)) := by
  simp only [graphHuntFullTypedSites, List.map_map,
    Function.comp_def]
  exact (List.attach_map_subtype_val _).symm

/-- The actual complete MapCode join fold, including diagonal turns. -/
noncomputable def graphHuntFullJoinedMap
    (graph : NumberedThreeColouringGraph) :
    FixedDartMap (huntCellForestCode
      (graphHalfMatrixScheduleProgram.run graph)).dartCount :=
  (graphHuntSignalInitialMap graph).joinFold
    (graphHuntFullTypedSites graph)

/-- Source-paid standard-TM2 numeric writer for the complete physical
join schedule. -/
noncomputable def graphHuntFullJoinFoldProgram :
    Program NumberedThreeColouringGraph
      (List ℕ × List ℕ) Graph Rows :=
  vertexCornerListCappedTablesProgram.comp
    (graphHuntCellForestTablesProgram.fanout
      graphHuntFullSitesProgram)

theorem graphHuntFullJoinFoldProgram_polytime :
    Undec.Core.Holant.Complexity.PolytimeComputable
      Graph Rows graphHuntFullJoinFoldProgram.run :=
  graphHuntFullJoinFoldProgram.polytime

theorem graphHuntFullJoinFoldProgram_outputSize :
    Undec.Core.Holant.Complexity.PolynomialOutputSize
      Graph Rows graphHuntFullJoinFoldProgram.run :=
  graphHuntFullJoinFoldProgram.outputSize

/-- Literal table equality for every numbered graph; no global
planarity premise enters the numeric compiler. -/
theorem graphHuntFullJoinFoldProgram_raw
    (graph : NumberedThreeColouringGraph) :
    graphHuntFullJoinFoldProgram.run graph =
      rawPottsTables (graphHuntFullJoinedMap graph).val := by
  rw [graphHuntFullJoinFoldProgram, Program.comp_run,
    Program.fanout_run, graphHuntCellForestTablesProgram_run,
    graphHuntFullSitesProgram_run,
    graphHuntFullTypedSites_values]
  rw [vertexCornerListCappedTablesProgram_raw]
  exact vertexCornerListNumericFold_raw
    (graphHuntSignalInitialMap graph)
    (huntCellForestCode_isPlanar
      (graphHalfMatrixScheduleProgram.run graph)).1
    (graphHuntFullTypedSites graph)

theorem graphHuntFullJoinFoldProgram_entryBound
    (graph : NumberedThreeColouringGraph) :
    (graphHuntFullJoinFoldProgram.run graph).1.length +
      (graphHuntFullJoinFoldProgram.run graph).2.length ≤
        132 * (graph.vertexCount * graph.vertexCount) := by
  rw [graphHuntFullJoinFoldProgram_raw]
  simp only [rawPottsTables, List.length_ofFn]
  have hcount : (graphHuntFullJoinedMap graph).val.dartCount =
      (huntCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount :=
    (graphHuntFullJoinedMap graph).property
  rw [hcount, huntCellForestCode_dartCount]
  have hsize := graphHuntCellPrintedDarts_le_square graph
  omega

theorem graphHuntFullJoinFoldProgram_sourcePaidEntryBound
    (graph : NumberedThreeColouringGraph) :
    (graphHuntFullJoinFoldProgram.run graph).1.length +
      (graphHuntFullJoinFoldProgram.run graph).2.length ≤
        132 * (graph.encode.length * graph.encode.length) := by
  calc
    _ ≤ 132 * (graph.vertexCount * graph.vertexCount) :=
      graphHuntFullJoinFoldProgram_entryBound graph
    _ ≤ 132 * (graph.encode.length * graph.encode.length) := by
      apply Nat.mul_le_mul_left
      exact Nat.mul_le_mul graph.vertexCount_le_encode_length
        graph.vertexCount_le_encode_length

end Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellTablesProgram
