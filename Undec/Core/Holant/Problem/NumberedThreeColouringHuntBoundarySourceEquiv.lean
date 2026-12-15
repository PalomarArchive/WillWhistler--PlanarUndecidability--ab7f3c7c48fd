module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntFullBoundaryCount
public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntFullPacketBridge
public import Undec.Core.Holant.Problem.NumberedThreeColouringHalfMatrixPropagation
public import Undec.Core.Holant.Problem.NumberedThreeColouringHalfMatrixSemantics

/-!
# Source signals in accepted Hunt boundary assignments

The physical boundary assignment is defined on the source-paid cell
list. We extend its horizontal and vertical signals by a dummy value
outside the lower triangle, allowing the established propagation
theorems to be used without an infinite carrier of choices.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHalfMatrixGlueSchedule
open NumberedThreeColouringHalfMatrixPropagation
open NumberedThreeColouringHuntCellTablesProgram
open NumberedThreeColouringPhysicalSignalJoinFoldProgram
open scoped Classical

set_option maxHeartbeats 2000000

noncomputable def huntBoundaryHorizontal
    (graph : NumberedThreeColouringGraph)
    (boundary : HuntCellBoundaryAssignment
      (graphHalfMatrixScheduleProgram.run graph))
    (cell : ℕ × ℕ) : Fin 3 :=
  if hcell : cell ∈ halfMatrixCells graph.vertexCount then
    boundary (graphHuntCellFin graph cell hcell) 0 else 0

noncomputable def huntBoundaryVertical
    (graph : NumberedThreeColouringGraph)
    (boundary : HuntCellBoundaryAssignment
      (graphHalfMatrixScheduleProgram.run graph))
    (cell : ℕ × ℕ) : Fin 3 :=
  if hcell : cell ∈ halfMatrixCells graph.vertexCount then
    boundary (graphHuntCellFin graph cell hcell) 1 else 0

theorem huntBoundaryHorizontal_atCell
    (graph : NumberedThreeColouringGraph)
    (boundary : HuntCellBoundaryAssignment
      (graphHalfMatrixScheduleProgram.run graph))
    (cell : ℕ × ℕ)
    (hcell : cell ∈ halfMatrixCells graph.vertexCount) :
    huntBoundaryHorizontal graph boundary cell =
      boundary (graphHuntCellFin graph cell hcell) 0 := by
  simp [huntBoundaryHorizontal, hcell]

theorem huntBoundaryVertical_atCell
    (graph : NumberedThreeColouringGraph)
    (boundary : HuntCellBoundaryAssignment
      (graphHalfMatrixScheduleProgram.run graph))
    (cell : ℕ × ℕ)
    (hcell : cell ∈ halfMatrixCells graph.vertexCount) :
    huntBoundaryVertical graph boundary cell =
      boundary (graphHuntCellFin graph cell hcell) 1 := by
  simp [huntBoundaryVertical, hcell]

theorem huntFullBoundaryCompatible_east
    (graph : NumberedThreeColouringGraph)
    (boundary : HuntCellBoundaryAssignment
      (graphHalfMatrixScheduleProgram.run graph))
    (hcompatible : HuntFullBoundaryCompatible graph boundary)
    (i j : ℕ)
    (hjoin : ((i, j), (i, j + 1)) ∈ eastJoins graph.vertexCount) :
    let pair := ((i, j), (i, j + 1))
    let hrequest : (false, pair) ∈ graphSignalRequests graph := by
      exact List.mem_append.mpr
        (Or.inr (List.mem_map.mpr ⟨pair, hjoin, rfl⟩))
    let valid := graphHuntSignalRequest_validCells graph
      (false, pair) hrequest
    boundary (graphHuntCellFin graph pair.1 valid.1) 2 =
      boundary (graphHuntCellFin graph pair.2 valid.2) 0 := by
  have hrequest : (false, ((i, j), (i, j + 1))) ∈
      graphSignalRequests graph := by
    exact List.mem_append.mpr
      (Or.inr (List.mem_map.mpr ⟨((i, j), (i, j + 1)), hjoin, rfl⟩))
  simpa [HuntFullBoundaryCompatible] using
    hcompatible.1 (false, ((i, j), (i, j + 1))) hrequest

theorem huntFullBoundaryCompatible_south
    (graph : NumberedThreeColouringGraph)
    (boundary : HuntCellBoundaryAssignment
      (graphHalfMatrixScheduleProgram.run graph))
    (hcompatible : HuntFullBoundaryCompatible graph boundary)
    (i j : ℕ)
    (hjoin : ((i, j), (i + 1, j)) ∈ southJoins graph.vertexCount) :
    let pair := ((i, j), (i + 1, j))
    let hrequest : (true, pair) ∈ graphSignalRequests graph := by
      exact List.mem_append.mpr
        (Or.inl (List.mem_map.mpr ⟨pair, hjoin, rfl⟩))
    let valid := graphHuntSignalRequest_validCells graph
      (true, pair) hrequest
    boundary (graphHuntCellFin graph pair.1 valid.1) 3 =
      boundary (graphHuntCellFin graph pair.2 valid.2) 1 := by
  have hrequest : (true, ((i, j), (i + 1, j))) ∈
      graphSignalRequests graph := by
    exact List.mem_append.mpr
      (Or.inl (List.mem_map.mpr ⟨((i, j), (i + 1, j)), hjoin, rfl⟩))
  simpa [HuntFullBoundaryCompatible] using
    hcompatible.1 (true, ((i, j), (i + 1, j))) hrequest

/-- Accepted local crossover boundaries convert east physical port
joins into equality of the row's horizontal signals. -/
theorem huntBoundaryHorizontal_east
    (graph : NumberedThreeColouringGraph)
    (boundary : HuntCellBoundaryAssignment
      (graphHalfMatrixScheduleProgram.run graph))
    (hcompatible : HuntFullBoundaryCompatible graph boundary)
    (haccepted : HuntAllCellsAccepted
      (graphHalfMatrixScheduleProgram.run graph) boundary)
    (i j : ℕ)
    (hjoin : ((i, j), (i, j + 1)) ∈ eastJoins graph.vertexCount) :
    huntBoundaryHorizontal graph boundary (i, j) =
      huntBoundaryHorizontal graph boundary (i, j + 1) := by
  have hbounds := (eastJoins_mem_iff graph.vertexCount i j).mp hjoin
  have hfirst : (i, j) ∈ halfMatrixCells graph.vertexCount :=
    (halfMatrixCells_mem_iff _ _ _).mpr ⟨by omega, hbounds.2⟩
  have hsecond : (i, j + 1) ∈ halfMatrixCells graph.vertexCount :=
    (halfMatrixCells_mem_iff _ _ _).mpr hbounds
  have hlocal := (haccepted (graphHuntCellFin graph (i, j) hfirst)).1
  have hport := huntFullBoundaryCompatible_east
    graph boundary hcompatible i j hjoin
  calc
    huntBoundaryHorizontal graph boundary (i, j) =
        boundary (graphHuntCellFin graph (i, j) hfirst) 0 :=
          huntBoundaryHorizontal_atCell graph boundary _ hfirst
    _ = boundary (graphHuntCellFin graph (i, j) hfirst) 2 := hlocal
    _ = boundary (graphHuntCellFin graph (i, j + 1) hsecond) 0 := by
      simpa only using hport
    _ = huntBoundaryHorizontal graph boundary (i, j + 1) :=
      (huntBoundaryHorizontal_atCell graph boundary _ hsecond).symm

/-- Accepted local crossover boundaries convert south physical port
joins into equality of the column's vertical signals. -/
theorem huntBoundaryVertical_south
    (graph : NumberedThreeColouringGraph)
    (boundary : HuntCellBoundaryAssignment
      (graphHalfMatrixScheduleProgram.run graph))
    (hcompatible : HuntFullBoundaryCompatible graph boundary)
    (haccepted : HuntAllCellsAccepted
      (graphHalfMatrixScheduleProgram.run graph) boundary)
    (i j : ℕ)
    (hjoin : ((i, j), (i + 1, j)) ∈ southJoins graph.vertexCount) :
    huntBoundaryVertical graph boundary (i, j) =
      huntBoundaryVertical graph boundary (i + 1, j) := by
  have hbounds := (southJoins_mem_iff graph.vertexCount i j).mp hjoin
  have hfirst : (i, j) ∈ halfMatrixCells graph.vertexCount :=
    (halfMatrixCells_mem_iff _ _ _).mpr ⟨hbounds.1, by omega⟩
  have hsecond : (i + 1, j) ∈ halfMatrixCells graph.vertexCount :=
    (halfMatrixCells_mem_iff _ _ _).mpr ⟨by omega, hbounds.2⟩
  have hlocal := (haccepted (graphHuntCellFin graph (i, j) hfirst)).2.1
  have hport := huntFullBoundaryCompatible_south
    graph boundary hcompatible i j hjoin
  calc
    huntBoundaryVertical graph boundary (i, j) =
        boundary (graphHuntCellFin graph (i, j) hfirst) 1 :=
          huntBoundaryVertical_atCell graph boundary _ hfirst
    _ = boundary (graphHuntCellFin graph (i, j) hfirst) 3 := hlocal
    _ = boundary (graphHuntCellFin graph (i + 1, j) hsecond) 1 := by
      simpa only using hport
    _ = huntBoundaryVertical graph boundary (i + 1, j) :=
      (huntBoundaryVertical_atCell graph boundary _ hsecond).symm

/-- The native diagonal turn makes a column's vertical signal agree
with the corresponding row's horizontal signal. -/
theorem huntBoundaryVertical_diagonalTurn
    (graph : NumberedThreeColouringGraph)
    (boundary : HuntCellBoundaryAssignment
      (graphHalfMatrixScheduleProgram.run graph))
    (hcompatible : HuntFullBoundaryCompatible graph boundary)
    (haccepted : HuntAllCellsAccepted
      (graphHalfMatrixScheduleProgram.run graph) boundary)
    (i j : ℕ)
    (hturn : ((i + 1, i), (i, j)) ∈
      diagonalTurns graph.vertexCount) :
    huntBoundaryVertical graph boundary (i + 1, i) =
      huntBoundaryHorizontal graph boundary (i, j) := by
  have hvalid := graphHuntDiagonalTurn_validCells graph _ hturn
  have hlocal :=
    (haccepted (graphHuntCellFin graph (i, j) hvalid.2)).1
  have hport := hcompatible.2 _ hturn
  calc
    huntBoundaryVertical graph boundary (i + 1, i) =
        boundary (graphHuntCellFin graph (i + 1, i) hvalid.1) 1 :=
          huntBoundaryVertical_atCell graph boundary _ hvalid.1
    _ = boundary (graphHuntCellFin graph (i, j) hvalid.2) 2 := hport
    _ = boundary (graphHuntCellFin graph (i, j) hvalid.2) 0 :=
      hlocal.symm
    _ = huntBoundaryHorizontal graph boundary (i, j) :=
      (huntBoundaryHorizontal_atCell graph boundary _ hvalid.2).symm

/-- Every accepted cell has precisely the two source-vertex signals
selected by its lower-triangular coordinates. -/
theorem huntBoundary_cellSignals_eq_sourceSignals
    (graph : NumberedThreeColouringGraph)
    (boundary : HuntCellBoundaryAssignment
      (graphHalfMatrixScheduleProgram.run graph))
    (hcompatible : HuntFullBoundaryCompatible graph boundary)
    (haccepted : HuntAllCellsAccepted
      (graphHalfMatrixScheduleProgram.run graph) boundary)
    (i j : ℕ)
    (hcell : (i, j) ∈ halfMatrixCells graph.vertexCount) :
    (boundary (graphHuntCellFin graph (i, j) hcell) 0,
      boundary (graphHuntCellFin graph (i, j) hcell) 1) =
      (sourceSignal
        (huntBoundaryHorizontal graph boundary)
        (huntBoundaryVertical graph boundary) i,
       sourceSignal
        (huntBoundaryHorizontal graph boundary)
        (huntBoundaryVertical graph boundary) j) := by
  have hbounds := (halfMatrixCells_mem_iff graph.vertexCount i j).mp hcell
  have hprop := cell_signals_eq_sourceSignals graph.vertexCount
    (huntBoundaryHorizontal graph boundary)
    (huntBoundaryVertical graph boundary)
    (huntBoundaryHorizontal_east graph boundary hcompatible haccepted)
    (huntBoundaryVertical_south graph boundary hcompatible haccepted)
    (huntBoundaryVertical_diagonalTurn graph boundary hcompatible haccepted)
    i j hbounds.1 hbounds.2
  rw [huntBoundaryHorizontal_atCell graph boundary (i, j) hcell,
    huntBoundaryVertical_atCell graph boundary (i, j) hcell] at hprop
  exact hprop

/-- The source colour extracted from one accepted physical boundary
assignment. Width two ensures the vertex-zero column has a real cell. -/
noncomputable def huntBoundarySourceColour
    (graph : NumberedThreeColouringGraph)
    (boundary : HuntCellBoundaryAssignment
      (graphHalfMatrixScheduleProgram.run graph)) :
    Fin graph.vertexCount → Fin 3 :=
  fun vertex => sourceSignal
    (huntBoundaryHorizontal graph boundary)
    (huntBoundaryVertical graph boundary) vertex.val

/-- The mark read through the writer's coordinate index is the
original edge-occupancy bit at that lower-triangular cell. -/
theorem graphHuntCellMark_eq_cellOccupied
    (graph : NumberedThreeColouringGraph)
    (cell : ℕ × ℕ)
    (hcell : cell ∈ halfMatrixCells graph.vertexCount) :
    graphHuntCellMark graph cell =
      cellOccupied cell
        (graph.edges.map fun edge => (edge.1.val, edge.2.val)) := by
  have hindex : (halfMatrixCells graph.vertexCount).idxOf cell <
      (halfMatrixCells graph.vertexCount).length :=
    List.idxOf_lt_length_iff.mpr hcell
  have hget := List.getElem_idxOf hindex
  rw [graphHuntCellMark_eq_get graph cell hcell]
  simp only [graphHalfMatrixScheduleProgram_run, halfMatrixSchedule,
    List.getElem_map, graphHuntCellFin, graphHuntCellIndex,
    List.map_map, Function.comp_def]
  simpa [hget]

/-- Every accepted physical boundary assignment extracts a proper
source colouring against the exact marked request packet. -/
theorem huntBoundarySourceColour_scheduledProper
    (graph : NumberedThreeColouringGraph)
    (boundary : HuntCellBoundaryAssignment
      (graphHalfMatrixScheduleProgram.run graph))
    (hcompatible : HuntFullBoundaryCompatible graph boundary)
    (haccepted : HuntAllCellsAccepted
      (graphHalfMatrixScheduleProgram.run graph) boundary) :
    graph.ScheduledProper (huntBoundarySourceColour graph boundary) := by
  intro i j hmarked
  have hmark := (graph.schedule_marked_iff_cell i.val j.val).mp hmarked
  let cell := (i.val, j.val)
  have hcell : cell ∈ halfMatrixCells graph.vertexCount := hmark.1
  let index := graphHuntCellFin graph cell hcell
  have hgetmark :
      (graphHalfMatrixScheduleProgram.run graph)[index.val].2 = true := by
    rw [← graphHuntCellMark_eq_get graph cell hcell,
      graphHuntCellMark_eq_cellOccupied graph cell hcell]
    exact hmark.2
  have hlocal := haccepted index
  rw [hgetmark] at hlocal
  have hne : boundary index 0 ≠ boundary index 1 :=
    hlocal.2.2 rfl
  have hsignals := huntBoundary_cellSignals_eq_sourceSignals
    graph boundary hcompatible haccepted i.val j.val hcell
  have hfirst := congrArg Prod.fst hsignals
  have hsecond := congrArg Prod.snd hsignals
  change boundary index 0 =
    huntBoundarySourceColour graph boundary i at hfirst
  change boundary index 1 =
    huntBoundarySourceColour graph boundary j at hsecond
  rw [← hfirst, ← hsecond]
  exact hne

/-- A total numerical version of a source colouring, used only to
define an assignment at every listed cell without carrying bounds
in its function type. Valid cell coordinates always take the first
branch. -/
noncomputable def huntSourceAt
    (graph : NumberedThreeColouringGraph)
    (source : Fin graph.vertexCount → Fin 3)
    (vertex : ℕ) : Fin 3 :=
  if hvertex : vertex < graph.vertexCount then
    source ⟨vertex, hvertex⟩ else 0

theorem huntSourceAt_valid
    (graph : NumberedThreeColouringGraph)
    (source : Fin graph.vertexCount → Fin 3)
    (vertex : ℕ) (hvertex : vertex < graph.vertexCount) :
    huntSourceAt graph source vertex = source ⟨vertex, hvertex⟩ := by
  simp [huntSourceAt, hvertex]

/-- The four literal cell-port colours induced by a source vertex
assignment; W/E read the row and N/S read the column. -/
noncomputable def huntBoundaryFromSource
    (graph : NumberedThreeColouringGraph)
    (source : Fin graph.vertexCount → Fin 3) :
    HuntCellBoundaryAssignment
      (graphHalfMatrixScheduleProgram.run graph) :=
  fun index side =>
    let cell := (graphHalfMatrixScheduleProgram.run graph)[index.val].1
    if side = 0 ∨ side = 2 then
      huntSourceAt graph source cell.1
    else huntSourceAt graph source cell.2

theorem huntBoundaryFromSource_atCell
    (graph : NumberedThreeColouringGraph)
    (source : Fin graph.vertexCount → Fin 3)
    (cell : ℕ × ℕ)
    (hcell : cell ∈ halfMatrixCells graph.vertexCount)
    (side : Fin 4) :
    huntBoundaryFromSource graph source
        (graphHuntCellFin graph cell hcell) side =
      if side = 0 ∨ side = 2 then
        huntSourceAt graph source cell.1
      else huntSourceAt graph source cell.2 := by
  simp only [huntBoundaryFromSource]
  rw [graphHuntCellFin_coordinate graph cell hcell]

/-- Every source assignment obeys all south/east/diagonal port joins
when copied to the four exterior ports of each physical cell. -/
theorem huntBoundaryFromSource_compatible
    (graph : NumberedThreeColouringGraph)
    (source : Fin graph.vertexCount → Fin 3) :
    HuntFullBoundaryCompatible graph
      (huntBoundaryFromSource graph source) := by
  constructor
  · intro request hrequest
    have hchecked := graphSignalRequests_checked graph request hrequest
    rcases request with ⟨direction, ⟨first, second⟩⟩
    cases direction with
    | false =>
        simp only [Bool.false_eq_true, ite_false] at hchecked ⊢
        obtain ⟨cell, _, hpair⟩ := List.mem_map.mp hchecked
        obtain ⟨hfirst, hsecond⟩ := Prod.mk.inj hpair
        subst first
        subst second
        simp only [huntBoundaryFromSource_atCell]
        simp [east]
    | true =>
        simp only [ite_true] at hchecked ⊢
        obtain ⟨cell, _, hpair⟩ := List.mem_map.mp hchecked
        obtain ⟨hfirst, hsecond⟩ := Prod.mk.inj hpair
        subst first
        subst second
        simp only [huntBoundaryFromSource_atCell]
        simp [south]
  · intro pair hpair
    obtain ⟨cell, _, hvalue⟩ := List.mem_map.mp hpair
    obtain ⟨hfirst, hsecond⟩ := Prod.mk.inj hvalue
    rcases pair with ⟨first, second⟩
    change (cell.1 + 1, cell.1) = first at hfirst
    change cell = second at hsecond
    subst first
    subst second
    simp only [huntBoundaryFromSource_atCell]
    simp

theorem graphHuntSchedule_index_cell_valid
    (graph : NumberedThreeColouringGraph)
    (index : Fin (graphHalfMatrixScheduleProgram.run graph).length) :
    (graphHalfMatrixScheduleProgram.run graph)[index.val].1 ∈
      halfMatrixCells graph.vertexCount := by
  have hmember :
      (graphHalfMatrixScheduleProgram.run graph)[index.val] ∈
        graphHalfMatrixScheduleProgram.run graph :=
    List.getElem_mem index.isLt
  have hkey :
      (graphHalfMatrixScheduleProgram.run graph)[index.val].1 ∈
        (graphHalfMatrixScheduleProgram.run graph).map Prod.fst :=
    List.mem_map.mpr ⟨_, hmember, rfl⟩
  simpa only [graphRequests_coordinates] using hkey

theorem graphHuntCellFin_scheduleIndex
    (graph : NumberedThreeColouringGraph)
    (index : Fin (graphHalfMatrixScheduleProgram.run graph).length) :
    graphHuntCellFin graph
      (graphHalfMatrixScheduleProgram.run graph)[index.val].1
      (graphHuntSchedule_index_cell_valid graph index) = index := by
  apply Fin.ext
  have hnodup :
      ((graphHalfMatrixScheduleProgram.run graph).map Prod.fst).Nodup := by
    rw [graphRequests_coordinates]
    exact halfMatrixCells_nodup graph.vertexCount
  let keyIndex : Fin
      ((graphHalfMatrixScheduleProgram.run graph).map Prod.fst).length :=
    ⟨index.val, by simpa using index.isLt⟩
  have hindex := List.get_idxOf hnodup keyIndex
  simpa only [graphHuntCellFin, graphHuntCellIndex,
    keyIndex, List.get_eq_getElem, List.getElem_map] using hindex

/-- Source properness at the checked marked requests gives precisely
the local 64/66-dart cell acceptance predicate. -/
theorem huntBoundaryFromSource_allCellsAccepted
    (graph : NumberedThreeColouringGraph)
    (source : Fin graph.vertexCount → Fin 3)
    (hproper : graph.ScheduledProper source) :
    HuntAllCellsAccepted
      (graphHalfMatrixScheduleProgram.run graph)
      (huntBoundaryFromSource graph source) := by
  intro index
  let request := (graphHalfMatrixScheduleProgram.run graph)[index.val]
  let cell := request.1
  have hcell := graphHuntSchedule_index_cell_valid graph index
  have hbounds :=
    (halfMatrixCells_mem_iff graph.vertexCount cell.1 cell.2).mp hcell
  have hrow : cell.1 < graph.vertexCount := hbounds.2
  have hcol : cell.2 < graph.vertexCount := by omega
  change crossingBoundaryAccepted request.2
    (huntBoundaryFromSource graph source index)
  refine ⟨?_, ?_, ?_⟩
  · simp [huntBoundaryFromSource]
  · simp [huntBoundaryFromSource]
  · intro hmarked
    have hmember : request ∈ graphHalfMatrixScheduleProgram.run graph :=
      List.getElem_mem index.isLt
    have hmarkedMember :
        ((cell.1, cell.2), true) ∈
          graphHalfMatrixScheduleProgram.run graph := by
      have hreq : request = (cell, true) := Prod.ext rfl hmarked
      rw [hreq] at hmember
      exact hmember
    have hne := hproper ⟨cell.1, hrow⟩ ⟨cell.2, hcol⟩
      hmarkedMember
    change huntSourceAt graph source cell.1 ≠
      huntSourceAt graph source cell.2
    rw [huntSourceAt_valid graph source cell.1 hrow,
      huntSourceAt_valid graph source cell.2 hcol]
    exact hne

/-- The first physical cell supplies vertex zero, while each positive
vertex has a row-start cell. These are the source extraction sites. -/
theorem huntBoundarySourceColour_fromSource
    (graph : NumberedThreeColouringGraph)
    (htwo : 2 ≤ graph.vertexCount)
    (source : Fin graph.vertexCount → Fin 3) :
    huntBoundarySourceColour graph
      (huntBoundaryFromSource graph source) = source := by
  funext vertex
  by_cases hzero : vertex.val = 0
  · have hcell : (1, 0) ∈ halfMatrixCells graph.vertexCount :=
      (halfMatrixCells_mem_iff _ _ _).mpr ⟨by omega, by omega⟩
    have hvertex : vertex = ⟨0, by omega⟩ := Fin.ext hzero
    rw [hvertex]
    change sourceSignal
      (huntBoundaryHorizontal graph (huntBoundaryFromSource graph source))
      (huntBoundaryVertical graph (huntBoundaryFromSource graph source)) 0 = _
    rw [sourceSignal, ite_eq_left rfl,
      huntBoundaryVertical_atCell graph
        (huntBoundaryFromSource graph source) (1, 0) hcell,
      huntBoundaryFromSource_atCell graph source (1, 0) hcell 1]
    have hzeroBound : 0 < graph.vertexCount := by omega
    simp [huntSourceAt, hzeroBound]
  · have hcell : (vertex.val, 0) ∈
        halfMatrixCells graph.vertexCount :=
      (halfMatrixCells_mem_iff _ _ _).mpr ⟨by omega, vertex.isLt⟩
    change sourceSignal
      (huntBoundaryHorizontal graph (huntBoundaryFromSource graph source))
      (huntBoundaryVertical graph (huntBoundaryFromSource graph source))
        vertex.val = source vertex
    rw [sourceSignal, ite_eq_right hzero,
      huntBoundaryHorizontal_atCell graph
        (huntBoundaryFromSource graph source) (vertex.val, 0) hcell,
      huntBoundaryFromSource_atCell graph source (vertex.val, 0) hcell 0]
    simp [huntSourceAt, vertex.isLt]

/-- No accepted physical boundary degree of freedom remains beyond
the source-vertex colours: the four ports of each cell are forced. -/
theorem huntBoundaryFromSource_sourceColour
    (graph : NumberedThreeColouringGraph)
    (boundary : HuntCellBoundaryAssignment
      (graphHalfMatrixScheduleProgram.run graph))
    (hcompatible : HuntFullBoundaryCompatible graph boundary)
    (haccepted : HuntAllCellsAccepted
      (graphHalfMatrixScheduleProgram.run graph) boundary) :
    huntBoundaryFromSource graph
      (huntBoundarySourceColour graph boundary) = boundary := by
  funext index side
  let cell := (graphHalfMatrixScheduleProgram.run graph)[index.val].1
  have hcell := graphHuntSchedule_index_cell_valid graph index
  have hbounds :=
    (halfMatrixCells_mem_iff graph.vertexCount cell.1 cell.2).mp hcell
  have hrow : cell.1 < graph.vertexCount := hbounds.2
  have hcol : cell.2 < graph.vertexCount := by omega
  have hsignals := huntBoundary_cellSignals_eq_sourceSignals
    graph boundary hcompatible haccepted cell.1 cell.2 hcell
  rw [graphHuntCellFin_scheduleIndex graph index] at hsignals
  have hfirst := congrArg Prod.fst hsignals
  have hsecond := congrArg Prod.snd hsignals
  change boundary index 0 =
    huntBoundarySourceColour graph boundary ⟨cell.1, hrow⟩ at hfirst
  change boundary index 1 =
    huntBoundarySourceColour graph boundary ⟨cell.2, hcol⟩ at hsecond
  have hlocal := haccepted index
  change (if side = 0 ∨ side = 2 then
      huntSourceAt graph (huntBoundarySourceColour graph boundary) cell.1
    else huntSourceAt graph (huntBoundarySourceColour graph boundary) cell.2) =
      boundary index side
  rw [huntSourceAt_valid graph
    (huntBoundarySourceColour graph boundary) cell.1 hrow,
    huntSourceAt_valid graph
      (huntBoundarySourceColour graph boundary) cell.2 hcol]
  fin_cases side
  · simpa using hfirst.symm
  · simpa using hsecond.symm
  · simpa using hfirst.symm.trans hlocal.1
  · simpa using hsecond.symm.trans hlocal.2.1

/-- Exact semantic bijection between accepted physical four-port
assignments and colourings of the checked source mark table. -/
noncomputable def huntAcceptedBoundariesEquivSource
    (graph : NumberedThreeColouringGraph)
    (htwo : 2 ≤ graph.vertexCount) :
    HuntFullAcceptedBoundaries graph ≃
      {source : Fin graph.vertexCount → Fin 3 //
        graph.ScheduledProper source} where
  toFun boundary :=
    ⟨huntBoundarySourceColour graph boundary.1,
      huntBoundarySourceColour_scheduledProper graph boundary.1
        boundary.2.1 boundary.2.2⟩
  invFun source :=
    ⟨huntBoundaryFromSource graph source.1,
      huntBoundaryFromSource_compatible graph source.1,
      huntBoundaryFromSource_allCellsAccepted graph source.1 source.2⟩
  left_inv boundary := by
    apply Subtype.ext
    exact huntBoundaryFromSource_sourceColour graph boundary.1
      boundary.2.1 boundary.2.2
  right_inv source := by
    apply Subtype.ext
    exact huntBoundarySourceColour_fromSource graph htwo source.1

theorem huntAcceptedBoundaries_card_eq_scheduledCount
    (graph : NumberedThreeColouringGraph)
    (htwo : 2 ≤ graph.vertexCount) :
    Nat.card (HuntFullAcceptedBoundaries graph) =
      graph.scheduledCount := by
  classical
  rw [Nat.card_congr (huntAcceptedBoundariesEquivSource graph htwo),
    Nat.card_eq_fintype_card]
  unfold NumberedThreeColouringGraph.scheduledCount
  rw [Fintype.card_subtype, Finset.card_filter]

/-- Complete semantic count for the literal physical Hunt grid. The
only hypothesis beyond looplessness and width is successive
vertex-orbit separation of its printed join word. -/
theorem graphHuntFullColouring_card_eq_graphCount
    (graph : NumberedThreeColouringGraph)
    (hloop : graph.Loopless)
    (htwo : 2 ≤ graph.vertexCount)
    (hseparate : GraphHuntFullJoinOrbitGeometry graph) :
    Nat.card (CellColouring (graphHuntFullJoinedMap graph).val) =
      2 ^ (graphHalfMatrixScheduleProgram.run graph).length *
        graph.count := by
  rw [graphHuntFullColouring_card_eq_power_mul_boundaries graph hseparate,
    huntAcceptedBoundaries_card_eq_scheduledCount graph htwo,
    ← graph.count_eq_scheduledCount hloop]

/-- Once a geometric certificate makes the final map an official
planar Potts input, the same equality is its public oracle count. -/
theorem graphHuntFullPlanarCount_eq_graphCount
    (graph : NumberedThreeColouringGraph)
    (hloop : graph.Loopless)
    (htwo : 2 ≤ graph.vertexCount)
    (hseparate : GraphHuntFullJoinOrbitGeometry graph)
    (hplane : (graphHuntFullJoinedMap graph).val.IsPlane) :
    planarThreeColouringCount
      ⟨(graphHuntFullJoinedMap graph).val, hplane⟩ =
      2 ^ (graphHalfMatrixScheduleProgram.run graph).length *
        graph.count := by
  classical
  letI : Fintype (CellColouring (graphHuntFullJoinedMap graph).val) := by
    unfold CellColouring
    infer_instance
  rw [← graphHuntFullColouring_card_eq_graphCount
    graph hloop htwo hseparate]
  change (∑ colour : Fin (graphHuntFullJoinedMap graph).val.dartCount → Fin 3,
    if ProperThreeColouring (graphHuntFullJoinedMap graph).val colour
    then 1 else 0) = _
  rw [Nat.card_eq_fintype_card]
  change (∑ colour : Fin (graphHuntFullJoinedMap graph).val.dartCount → Fin 3,
    if ProperThreeColouring (graphHuntFullJoinedMap graph).val colour
    then 1 else 0) =
      Fintype.card {colour : Fin
        (graphHuntFullJoinedMap graph).val.dartCount → Fin 3 //
          ProperThreeColouring (graphHuntFullJoinedMap graph).val colour}
  rw [Fintype.card_subtype, Finset.card_filter]

/-- The physical orbit resource is now established for the entire
public south/east/turn packet, so the literal MapCode count no longer
needs a supplied separation hypothesis. -/
theorem graphHuntFullColouring_card_eq_graphCount_unconditional
    (graph : NumberedThreeColouringGraph)
    (hloop : graph.Loopless)
    (htwo : 2 ≤ graph.vertexCount) :
    Nat.card (CellColouring (graphHuntFullJoinedMap graph).val) =
      2 ^ (graphHalfMatrixScheduleProgram.run graph).length *
        graph.count :=
  graphHuntFullColouring_card_eq_graphCount graph hloop htwo
    (graphHuntFullJoinOrbitGeometry graph)

/-- The corresponding official planar oracle count, conditional only
on an actual plane-map certificate for the final printed rotation. -/
theorem graphHuntFullPlanarCount_eq_graphCount_unconditional
    (graph : NumberedThreeColouringGraph)
    (hloop : graph.Loopless)
    (htwo : 2 ≤ graph.vertexCount)
    (hplane : (graphHuntFullJoinedMap graph).val.IsPlane) :
    planarThreeColouringCount
      ⟨(graphHuntFullJoinedMap graph).val, hplane⟩ =
      2 ^ (graphHalfMatrixScheduleProgram.run graph).length *
        graph.count :=
  graphHuntFullPlanarCount_eq_graphCount graph hloop htwo
    (graphHuntFullJoinOrbitGeometry graph) hplane

end Undec.Core.Holant.Problem
