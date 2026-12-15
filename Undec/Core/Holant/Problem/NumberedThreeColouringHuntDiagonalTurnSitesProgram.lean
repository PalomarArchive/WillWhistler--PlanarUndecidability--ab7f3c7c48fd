module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntSignalSitesProgram
public import Undec.Core.Holant.Problem.NumberedThreeColouringHalfMatrixGlueSchedule
public import Undec.Core.Holant.Complexity.Structured.RetainedWordRow
public import Undec.Core.Holant.Complexity.Structured.Finite
public import Undec.Core.Holant.Complexity.Structured.Natural
public import Mathlib.Tactic

/-!
# Source-paid diagonal turns for the Hunt grid

After the south and east shared-side joins, each diagonal turn joins
the north port of cell `(i+1,i)` to the east port of `(i,i-1)`.
The first north predecessor is 6 or 65 according to its mark; the
second east predecessor is always 20. This module prints only the
exact numeric corner pairs. Later geometry must certify their faces.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellTablesProgram

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Complexity.Structured
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHalfMatrixGlueSchedule

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

local notation "N" => natBitEncoding
local notation "Cell" => prodBitEncoding N N
local notation "Join" => prodBitEncoding Cell Cell
local notation "Joins" => listBitEncoding Join
local notation "Sites" => prodBitEncoding N N
local notation "SiteList" => listBitEncoding Sites
local notation "Graph" => numberedThreeColouringBitEncoding
private noncomputable abbrev GraphJoin := prodBitEncoding Graph Join

/-- Source-paid canonical diagonal-turn coordinate packet. -/
noncomputable def graphHuntDiagonalTurnsProgram :
    Program NumberedThreeColouringGraph
      (List ((ℕ × ℕ) × (ℕ × ℕ))) Graph Joins := by
  let unaryWidth :=
    (projectFirst unaryNatBitEncoding (listBitEncoding N)).comp
      NumberedThreeColouringPublicParser.graphUnaryFieldsProgram
  exact diagonalTurnsProgram.comp unaryWidth

@[simp] theorem graphHuntDiagonalTurnsProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphHuntDiagonalTurnsProgram.run graph =
      diagonalTurns graph.vertexCount := by
  simp [graphHuntDiagonalTurnsProgram]

/-- Global predecessor corners of one diagonal turn. -/
noncomputable def graphHuntDiagonalTurnSite
    (graph : NumberedThreeColouringGraph)
    (pair : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ × ℕ :=
  (graphHuntCellOffset graph pair.1 +
      (if graphHuntCellMark graph pair.1 then 65 else 6),
   graphHuntCellOffset graph pair.2 + 20)

private noncomputable def graphHuntDiagonalTurnSiteProgram :
    Program (NumberedThreeColouringGraph ×
      ((ℕ × ℕ) × (ℕ × ℕ)))
      (ℕ × ℕ) GraphJoin Sites := by
  let graph := projectFirst Graph Join
  let pair := projectSecond Graph Join
  let first := (projectFirst Cell Cell).comp pair
  let second := (projectSecond Cell Cell).comp pair
  let firstOffset := graphHuntCellOffsetProgram.comp
    (graph.fanout first)
  let secondOffset := graphHuntCellOffsetProgram.comp
    (graph.fanout second)
  let firstMark := graphHuntCellMarkProgram.comp
    (graph.fanout first)
  let firstCorner :=
    (ofFiniteDomain boolBitEncoding N
      (fun marked : Bool => if marked then 65 else 6)).comp firstMark
  let secondCorner := constant GraphJoin N 20
  exact (add.comp (firstOffset.fanout firstCorner)).fanout
    (add.comp (secondOffset.fanout secondCorner))

@[simp] private theorem graphHuntDiagonalTurnSiteProgram_run
    (graph : NumberedThreeColouringGraph)
    (pair : (ℕ × ℕ) × (ℕ × ℕ)) :
    graphHuntDiagonalTurnSiteProgram.run (graph, pair) =
      graphHuntDiagonalTurnSite graph pair := by
  rcases pair with ⟨first, second⟩
  simp [graphHuntDiagonalTurnSiteProgram,
    graphHuntDiagonalTurnSite]

/-- The exact checked turn packet, in source-cell order. -/
noncomputable def graphHuntDiagonalTurnSites
    (graph : NumberedThreeColouringGraph) :
    List (ℕ × ℕ) :=
  (diagonalTurns graph.vertexCount).map
    (graphHuntDiagonalTurnSite graph)

@[no_expose] noncomputable def graphHuntDiagonalTurnSitesProgram :
    Program NumberedThreeColouringGraph
      (List (ℕ × ℕ)) Graph SiteList :=
  (retainedWordRow graphHuntDiagonalTurnSiteProgram).comp
    ((Program.identity Graph).fanout graphHuntDiagonalTurnsProgram)

@[simp] theorem graphHuntDiagonalTurnSitesProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphHuntDiagonalTurnSitesProgram.run graph =
      graphHuntDiagonalTurnSites graph := by
  simp [graphHuntDiagonalTurnSitesProgram,
    graphHuntDiagonalTurnSites]

theorem graphHuntDiagonalTurnSites_polytime :
    Undec.Core.Holant.Complexity.PolytimeComputable
      Graph SiteList graphHuntDiagonalTurnSitesProgram.run :=
  graphHuntDiagonalTurnSitesProgram.polytime

theorem graphHuntDiagonalTurnSites_outputSize :
    Undec.Core.Holant.Complexity.PolynomialOutputSize
      Graph SiteList graphHuntDiagonalTurnSitesProgram.run :=
  graphHuntDiagonalTurnSitesProgram.outputSize

theorem graphHuntDiagonalTurnSites_length_le_square
    (graph : NumberedThreeColouringGraph) :
    (graphHuntDiagonalTurnSites graph).length ≤
      graph.vertexCount * graph.vertexCount := by
  simpa [graphHuntDiagonalTurnSites] using
    diagonalTurns_length_le_square graph.vertexCount

theorem diagonalTurn_cells_mem
    (graph : NumberedThreeColouringGraph)
    (pair : (ℕ × ℕ) × (ℕ × ℕ))
    (hpair : pair ∈ diagonalTurns graph.vertexCount) :
    pair.1 ∈ halfMatrixCells graph.vertexCount ∧
      pair.2 ∈ halfMatrixCells graph.vertexCount := by
  obtain ⟨cell, hfiltered, hvalue⟩ := List.mem_map.mp hpair
  obtain ⟨hcell, hcondition⟩ := List.mem_filter.mp hfiltered
  simp only [decide_eq_true_eq] at hcondition
  have hbound : cell.1 + 1 < graph.vertexCount := by
    exact hcondition.2
  rcases pair with ⟨first, second⟩
  obtain ⟨hfirst, hsecond⟩ := Prod.mk.inj hvalue
  subst first
  subst second
  refine ⟨(halfMatrixCells_mem_iff graph.vertexCount
    (cell.1 + 1) cell.1).mpr ⟨by omega, hbound⟩,
    hcell⟩

/-- The turn site is the typed north/east corner pair at the two
scheduled physical block offsets. -/
theorem graphHuntDiagonalTurnSite_eq_forestCorners
    (graph : NumberedThreeColouringGraph)
    (pair : (ℕ × ℕ) × (ℕ × ℕ))
    (hfirst : pair.1 ∈ halfMatrixCells graph.vertexCount)
    (hsecond : pair.2 ∈ halfMatrixCells graph.vertexCount) :
    let requests := graphHalfMatrixScheduleProgram.run graph
    let first := graphHuntCellFin graph pair.1 hfirst
    let second := graphHuntCellFin graph pair.2 hsecond
    graphHuntDiagonalTurnSite graph pair =
      ((huntCellForestCorner requests first 1).val,
       (huntCellForestCorner requests second 2).val) := by
  let requests := graphHalfMatrixScheduleProgram.run graph
  let first := graphHuntCellFin graph pair.1 hfirst
  let second := graphHuntCellFin graph pair.2 hsecond
  have hmark : graphHuntCellMark graph pair.1 =
      requests[first.val].2 :=
    graphHuntCellMark_eq_get graph pair.1 hfirst
  have hfirstLocal :
      (if graphHuntCellMark graph pair.1 then 65 else 6) =
        (huntCellLocalCorner requests[first.val].2 1).val := by
    rw [hmark]
    cases requests[first.val].2 <;> decide
  have hsecondLocal :
      20 = (huntCellLocalCorner requests[second.val].2 2).val := by
    cases requests[second.val].2 <;> decide
  simp only [graphHuntDiagonalTurnSite, graphHuntCellOffset,
    huntCellForestCorner_val]
  exact Prod.ext
    (congrArg (huntCellBlockOffset requests first.val + ·) hfirstLocal)
    (congrArg (huntCellBlockOffset requests second.val + ·) hsecondLocal)

theorem graphHuntDiagonalTurnSite_checked
    (graph : NumberedThreeColouringGraph)
    (pair : (ℕ × ℕ) × (ℕ × ℕ))
    (hpair : pair ∈ diagonalTurns graph.vertexCount) :
    let requests := graphHalfMatrixScheduleProgram.run graph
    let first := graphHuntCellFin graph pair.1
      (diagonalTurn_cells_mem graph pair hpair).1
    let second := graphHuntCellFin graph pair.2
      (diagonalTurn_cells_mem graph pair hpair).2
    graphHuntDiagonalTurnSite graph pair =
      ((huntCellForestCorner requests first 1).val,
       (huntCellForestCorner requests second 2).val) := by
  exact graphHuntDiagonalTurnSite_eq_forestCorners graph pair
    (diagonalTurn_cells_mem graph pair hpair).1
    (diagonalTurn_cells_mem graph pair hpair).2

theorem graphHuntDiagonalTurnSite_dartBounds
    (graph : NumberedThreeColouringGraph)
    (pair : (ℕ × ℕ) × (ℕ × ℕ))
    (hpair : pair ∈ diagonalTurns graph.vertexCount) :
    (graphHuntDiagonalTurnSite graph pair).1 <
        (huntCellForestCode
          (graphHalfMatrixScheduleProgram.run graph)).dartCount ∧
      (graphHuntDiagonalTurnSite graph pair).2 <
        (huntCellForestCode
          (graphHalfMatrixScheduleProgram.run graph)).dartCount := by
  have h := graphHuntDiagonalTurnSite_checked graph pair hpair
  dsimp only at h
  rw [h]
  exact ⟨(huntCellForestCorner _ _ _).isLt,
    (huntCellForestCorner _ _ _).isLt⟩

end Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellTablesProgram
