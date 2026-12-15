module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntSignalSitesProgram
public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntForestTablesProgram
public import Undec.Core.Holant.Problem.PlanarPottsVertexCornerListProgram
public import Mathlib.Tactic

/-!
# Exact source-paid Hunt intercell join table

The public graph program starts from the separate 64/66-dart Hunt
cells and performs the checked south-then-east corner joins on one
fixed dart carrier. Its result is literally the two tables of that
MapCode join fold. The table equality is unconditional; planarity of
the entire joined lower-triangular grid is a separate geometric
obligation.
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
private abbrev Sites := prodBitEncoding N N
private abbrev SiteList := listBitEncoding Sites
local notation "Graph" => numberedThreeColouringBitEncoding

theorem graphHuntSignalSites_dartBounds
    (graph : NumberedThreeColouringGraph)
    (site : ℕ × ℕ)
    (hsite : site ∈ graphHuntSignalSites graph) :
    site.1 < (huntCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount ∧
      site.2 < (huntCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount := by
  obtain ⟨request, hrequest, rfl⟩ := List.mem_map.mp hsite
  exact graphHuntSignalSite_dartBounds graph request hrequest

/-- Lift each numeric pair through its proved physical dart bounds.
No distinct-vertex or same-face condition is used here. -/
noncomputable def graphHuntSignalTypedSites
    (graph : NumberedThreeColouringGraph) :
    List (Fin (huntCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount ×
      Fin (huntCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount) :=
  (graphHuntSignalSites graph).attach.map fun ⟨site, hsite⟩ =>
    (⟨site.1, (graphHuntSignalSites_dartBounds graph site hsite).1⟩,
     ⟨site.2, (graphHuntSignalSites_dartBounds graph site hsite).2⟩)

theorem graphHuntSignalTypedSites_values
    (graph : NumberedThreeColouringGraph) :
    graphHuntSignalSites graph =
      (graphHuntSignalTypedSites graph).map
        (fun site => (site.1.val, site.2.val)) := by
  simp only [graphHuntSignalTypedSites, List.map_map,
    Function.comp_def]
  exact (List.attach_map_subtype_val _).symm

noncomputable def graphHuntSignalInitialMap
    (graph : NumberedThreeColouringGraph) :
    FixedDartMap (huntCellForestCode
      (graphHalfMatrixScheduleProgram.run graph)).dartCount :=
  ⟨huntCellForestCode
    (graphHalfMatrixScheduleProgram.run graph), rfl⟩

/-- The mathematical map after all checked south and east joins.
The joins are defined on every input, independently of whether the
chosen corners are cofacial at later stages. -/
noncomputable def graphHuntSignalJoinedMap
    (graph : NumberedThreeColouringGraph) :
    FixedDartMap (huntCellForestCode
      (graphHalfMatrixScheduleProgram.run graph)).dartCount :=
  (graphHuntSignalInitialMap graph).joinFold
    (graphHuntSignalTypedSites graph)

/-- The standard-TM2 numeric writer applies the complete checked
corner request list to the exact forest table. -/
noncomputable def graphHuntSignalJoinFoldProgram :
    Program NumberedThreeColouringGraph
      (List ℕ × List ℕ) Graph Rows :=
  vertexCornerListCappedTablesProgram.comp
    (graphHuntCellForestTablesProgram.fanout
      graphHuntSignalSitesProgram)

theorem graphHuntSignalJoinFoldProgram_polytime :
    Undec.Core.Holant.Complexity.PolytimeComputable
      Graph Rows graphHuntSignalJoinFoldProgram.run :=
  graphHuntSignalJoinFoldProgram.polytime

theorem graphHuntSignalJoinFoldProgram_outputSize :
    Undec.Core.Holant.Complexity.PolynomialOutputSize
      Graph Rows graphHuntSignalJoinFoldProgram.run :=
  graphHuntSignalJoinFoldProgram.outputSize

/-- Literal table equality for the printed output and typed MapCode
fold. No geometry hypothesis is hidden in the table compiler. -/
theorem graphHuntSignalJoinFoldProgram_raw
    (graph : NumberedThreeColouringGraph) :
    graphHuntSignalJoinFoldProgram.run graph =
      rawPottsTables (graphHuntSignalJoinedMap graph).val := by
  rw [graphHuntSignalJoinFoldProgram, Program.comp_run,
    Program.fanout_run, graphHuntCellForestTablesProgram_run,
    graphHuntSignalSitesProgram_run,
    graphHuntSignalTypedSites_values]
  rw [vertexCornerListCappedTablesProgram_raw]
  exact vertexCornerListNumericFold_raw
    (graphHuntSignalInitialMap graph)
    (huntCellForestCode_isPlanar
      (graphHalfMatrixScheduleProgram.run graph)).1
    (graphHuntSignalTypedSites graph)

/-- Both output rows have the exact fixed-carrier length, bounded by
the source's unary vertex budget. -/
theorem graphHuntSignalJoinFoldProgram_entryBound
    (graph : NumberedThreeColouringGraph) :
    (graphHuntSignalJoinFoldProgram.run graph).1.length +
      (graphHuntSignalJoinFoldProgram.run graph).2.length ≤
        132 * (graph.vertexCount * graph.vertexCount) := by
  rw [graphHuntSignalJoinFoldProgram_raw]
  simp only [rawPottsTables, List.length_ofFn]
  have hcount : (graphHuntSignalJoinedMap graph).val.dartCount =
      (huntCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount :=
    (graphHuntSignalJoinedMap graph).property
  rw [hcount, huntCellForestCode_dartCount]
  have hsize := graphHuntCellPrintedDarts_le_square graph
  omega

theorem graphHuntSignalJoinFoldProgram_sourcePaidEntryBound
    (graph : NumberedThreeColouringGraph) :
    (graphHuntSignalJoinFoldProgram.run graph).1.length +
      (graphHuntSignalJoinFoldProgram.run graph).2.length ≤
        132 * (graph.encode.length * graph.encode.length) := by
  calc
    _ ≤ 132 * (graph.vertexCount * graph.vertexCount) :=
      graphHuntSignalJoinFoldProgram_entryBound graph
    _ ≤ 132 * (graph.encode.length * graph.encode.length) := by
      apply Nat.mul_le_mul_left
      exact Nat.mul_le_mul graph.vertexCount_le_encode_length
        graph.vertexCount_le_encode_length

end Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellTablesProgram
