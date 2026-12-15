module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHalfMatrixSchedule
public import Undec.Core.Holant.Problem.NumberedThreeColouringGraph
public import Undec.Core.Holant.Problem.PlanarThreeColouringFusedAnchorNumberedGraph

/-!
# The lower-triangular mark table preserves graph colourings

Each strict lower cell records whether either orientation of its
unordered vertex pair appears in the source edge list. For a loopless
graph, testing colour inequalities at exactly the marked cells is
equivalent to testing every source edge occurrence. Parallel copies
and edge order therefore cannot alter the planarizer's intended count.

This is the semantic table law; physical boxes and planar embedding
are separate from it.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open NumberedThreeColouringHalfMatrixSchedule
open scoped Classical BigOperators

local notation "numericEdges" => (fun graph : NumberedThreeColouringGraph =>
  List.map (fun edge => (Fin.val (Prod.fst edge), Fin.val (Prod.snd edge)))
    (NumberedThreeColouringGraph.edges graph))

/-- The cell table condition for a complete numbered graph. -/
def NumberedThreeColouringGraph.MarkedCellProper
    (graph : NumberedThreeColouringGraph)
    (colour : Fin graph.vertexCount → Fin 3) : Prop :=
  ∀ i j : Fin graph.vertexCount,
    (i.val, j.val) ∈ halfMatrixCells graph.vertexCount →
    cellOccupied (i.val, j.val) (numericEdges graph) = true →
    colour i ≠ colour j

/-- The marked lower-triangular table enforces exactly the ordinary
source graph's proper-colouring condition, including duplicate edges. -/
theorem NumberedThreeColouringGraph.proper_iff_markedCellProper
    (graph : NumberedThreeColouringGraph)
    (hloop : graph.Loopless)
    (colour : Fin graph.vertexCount → Fin 3) :
    graph.Proper colour ↔ graph.MarkedCellProper colour := by
  constructor
  · intro hproper i j _ hmark
    obtain ⟨edge, hmem, hdir⟩ :=
      (cellOccupied_eq_true_iff (i.val, j.val) (numericEdges graph)).mp hmark
    obtain ⟨source, hsource, rfl⟩ := List.mem_map.mp hmem
    rcases source with ⟨first, second⟩
    rcases hdir with hforward | hreverse
    · obtain ⟨hfirst, hsecond⟩ := Prod.mk.inj hforward
      have hfi : first = i := Fin.ext hfirst
      have hsj : second = j := Fin.ext hsecond
      simpa [hfi, hsj] using hproper (first, second) hsource
    · obtain ⟨hfirst, hsecond⟩ := Prod.mk.inj hreverse
      have hfj : first = j := Fin.ext hfirst
      have hsi : second = i := Fin.ext hsecond
      exact (by simpa [hfj, hsi] using
        (hproper (first, second) hsource).symm)
  · intro hmarked edge hedge
    have hne : edge.1.val ≠ edge.2.val := by
      intro hval
      exact hloop edge hedge (Fin.ext hval)
    have hmember :
        (edge.1.val, edge.2.val) ∈ numericEdges graph := by
      exact List.mem_map.mpr ⟨edge, hedge, rfl⟩
    by_cases hfirst : edge.2.val < edge.1.val
    · have hcell : (edge.1.val, edge.2.val) ∈
          halfMatrixCells graph.vertexCount :=
        (halfMatrixCells_mem_iff _ _ _).mpr ⟨hfirst, edge.1.isLt⟩
      have hmark :
          cellOccupied (edge.1.val, edge.2.val)
            (numericEdges graph) = true :=
        (cellOccupied_eq_true_iff _ _).mpr
          ⟨(edge.1.val, edge.2.val), hmember, Or.inl rfl⟩
      exact hmarked edge.1 edge.2 hcell hmark
    · have hsecond : edge.1.val < edge.2.val := by omega
      have hcell : (edge.2.val, edge.1.val) ∈
          halfMatrixCells graph.vertexCount :=
        (halfMatrixCells_mem_iff _ _ _).mpr ⟨hsecond, edge.2.isLt⟩
      have hmark :
          cellOccupied (edge.2.val, edge.1.val)
            (numericEdges graph) = true :=
        (cellOccupied_eq_true_iff _ _).mpr
          ⟨(edge.1.val, edge.2.val), hmember, Or.inr rfl⟩
      exact (hmarked edge.2 edge.1 hcell hmark).symm

/-- Counting via the Boolean cell table, before any physical gadget
is substituted at its marked or unmarked positions. -/
noncomputable def NumberedThreeColouringGraph.markedCellCount
    (graph : NumberedThreeColouringGraph) : ℕ :=
  ∑ colour : Fin graph.vertexCount → Fin 3,
    if graph.MarkedCellProper colour then 1 else 0

theorem NumberedThreeColouringGraph.count_eq_markedCellCount
    (graph : NumberedThreeColouringGraph)
    (hloop : graph.Loopless) :
    graph.count = graph.markedCellCount := by
  classical
  unfold NumberedThreeColouringGraph.count
    NumberedThreeColouringGraph.markedCellCount
  apply Finset.sum_congr rfl
  intro colour _
  simp only [graph.proper_iff_markedCellProper hloop colour]

/-- A marked request in the actual checked output program is the
same Boolean cell test used by `MarkedCellProper`. -/
theorem NumberedThreeColouringGraph.schedule_marked_iff_cell
    (graph : NumberedThreeColouringGraph)
    (i j : ℕ) :
    ((i, j), true) ∈ graphHalfMatrixScheduleProgram.run graph ↔
      (i, j) ∈ halfMatrixCells graph.vertexCount ∧
        cellOccupied (i, j) (numericEdges graph) = true := by
  simp [graphHalfMatrixScheduleProgram_run,
    halfMatrixSchedule, List.mem_map]

/-- Properness tested directly on the checked machine's request
packet, rather than a separately written mathematical table. -/
def NumberedThreeColouringGraph.ScheduledProper
    (graph : NumberedThreeColouringGraph)
    (colour : Fin graph.vertexCount → Fin 3) : Prop :=
  ∀ i j : Fin graph.vertexCount,
    ((i.val, j.val), true) ∈
      graphHalfMatrixScheduleProgram.run graph →
    colour i ≠ colour j

theorem NumberedThreeColouringGraph.proper_iff_scheduledProper
    (graph : NumberedThreeColouringGraph)
    (hloop : graph.Loopless)
    (colour : Fin graph.vertexCount → Fin 3) :
    graph.Proper colour ↔ graph.ScheduledProper colour := by
  rw [graph.proper_iff_markedCellProper hloop]
  unfold NumberedThreeColouringGraph.MarkedCellProper
    NumberedThreeColouringGraph.ScheduledProper
  simp only [graph.schedule_marked_iff_cell]
  tauto

/-- Count colourings against the actual output request packet. -/
noncomputable def NumberedThreeColouringGraph.scheduledCount
    (graph : NumberedThreeColouringGraph) : ℕ :=
  ∑ colour : Fin graph.vertexCount → Fin 3,
    if graph.ScheduledProper colour then 1 else 0

theorem NumberedThreeColouringGraph.count_eq_scheduledCount
    (graph : NumberedThreeColouringGraph)
    (hloop : graph.Loopless) :
    graph.count = graph.scheduledCount := by
  classical
  unfold NumberedThreeColouringGraph.count
    NumberedThreeColouringGraph.scheduledCount
  apply Finset.sum_congr rfl
  intro colour _
  simp only [graph.proper_iff_scheduledProper hloop colour]

/-- The source-paid marked request packet has the expected formula
count before boxes are physically substituted. -/
theorem fusedAnchorNumberedGraph_scheduledCount
    (formula : PositiveOneInThreeCNF) :
    (fusedAnchorNumberedGraph formula).scheduledCount =
      6 * formula.count := by
  rw [← (fusedAnchorNumberedGraph formula).count_eq_scheduledCount
    (fusedAnchorNumberedGraph_loopless formula)]
  exact fusedAnchorNumberedGraph_count formula

/-- The fused-anchor source always gives the grid a first physical
box `(1,0)`, even when it has no source variables or clauses. -/
theorem fusedAnchorNumberedGraph_firstCell
    (formula : PositiveOneInThreeCNF) :
    (1, 0) ∈
      halfMatrixCells (fusedAnchorNumberedGraph formula).vertexCount := by
  rw [halfMatrixCells_mem_iff]
  simp only [fusedAnchorNumberedGraph_vertexCount]
  omega

/-- The fully marked triangular table for the source graph still has
exactly six colour frames per satisfying one-in-three assignment. -/
theorem fusedAnchorNumberedGraph_markedCellCount
    (formula : PositiveOneInThreeCNF) :
    (fusedAnchorNumberedGraph formula).markedCellCount =
      6 * formula.count := by
  rw [← (fusedAnchorNumberedGraph formula).count_eq_markedCellCount
    (fusedAnchorNumberedGraph_loopless formula)]
  exact fusedAnchorNumberedGraph_count formula

end Undec.Core.Holant.Problem
