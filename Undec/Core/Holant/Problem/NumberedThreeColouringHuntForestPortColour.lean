module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntForestColourSplit
public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntSignalSitesProgram
public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntSignalJoinFoldProgram

/-!
# Fixed-carrier Hunt corner equalities read literal signal ports

The source-paid join program prints predecessor corners in the initial
forest. Proper forest colourings are constant around each vertex, so
equality of selected corner colours is exactly equality of the stated
W/N/E/S terminal colours. The first theorem is independent of the
south/east/diagonal schedule and can be reused for every join family.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open NumberedThreeColouringHuntCellTablesProgram
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringPhysicalSignalJoinFoldProgram

/-- Both endpoints of a checked south/east request name real
lower-triangular Hunt cells. The site module proves this internally;
we expose it here for the boundary-family semantics. -/
theorem graphHuntSignalRequest_validCells
    (graph : NumberedThreeColouringGraph)
    (request : SignalRequest)
    (hrequest : request ∈ graphSignalRequests graph) :
    request.2.1 ∈ halfMatrixCells graph.vertexCount ∧
      request.2.2 ∈ halfMatrixCells graph.vertexCount := by
  have hchecked := graphSignalRequests_checked graph request hrequest
  rcases request with ⟨southFlag, ⟨first, second⟩⟩
  cases southFlag
  · simp only [Bool.false_eq_true, ite_false] at hchecked
    obtain ⟨cell, hcell, hpair⟩ :=
      List.mem_map.mp (show (first, second) ∈
        NumberedThreeColouringHalfMatrixGlueSchedule.eastJoins
          graph.vertexCount from hchecked)
    obtain ⟨hvalid, heast⟩ := List.mem_filter.mp hcell
    obtain ⟨_, _⟩ := Prod.mk.inj hpair
    subst first
    subst second
    refine ⟨hvalid,
      (halfMatrixCells_mem_iff graph.vertexCount
        (NumberedThreeColouringHalfMatrixGlueSchedule.east cell).1
        (NumberedThreeColouringHalfMatrixGlueSchedule.east cell).2).mpr ?_⟩
    have hbounds :=
      (halfMatrixCells_mem_iff graph.vertexCount cell.1 cell.2).mp hvalid
    simp [NumberedThreeColouringHalfMatrixGlueSchedule.east] at heast ⊢
    omega
  · simp only [ite_true] at hchecked
    obtain ⟨cell, hcell, hpair⟩ :=
      List.mem_map.mp (show (first, second) ∈
        NumberedThreeColouringHalfMatrixGlueSchedule.southJoins
          graph.vertexCount from hchecked)
    obtain ⟨hvalid, hsouth⟩ := List.mem_filter.mp hcell
    obtain ⟨_, _⟩ := Prod.mk.inj hpair
    subst first
    subst second
    refine ⟨hvalid,
      (halfMatrixCells_mem_iff graph.vertexCount
        (NumberedThreeColouringHalfMatrixGlueSchedule.south cell).1
        (NumberedThreeColouringHalfMatrixGlueSchedule.south cell).2).mpr ?_⟩
    have hbounds :=
      (halfMatrixCells_mem_iff graph.vertexCount cell.1 cell.2).mp hvalid
    simp [NumberedThreeColouringHalfMatrixGlueSchedule.south] at hsouth ⊢
    omega

theorem huntForest_cornerEquality_iff_portEquality
    (requests : List ((ℕ × ℕ) × Bool))
    (first second : Fin requests.length)
    (firstSide secondSide : Fin 4)
    (colour : Fin (huntCellForestCode requests).dartCount → Fin 3)
    (hproper : ProperThreeColouring
      (huntCellForestCode requests) colour) :
    colour (huntCellForestCorner requests first firstSide) =
        colour (huntCellForestCorner requests second secondSide) ↔
      colour (huntCellForestPort requests first firstSide) =
        colour (huntCellForestPort requests second secondSide) := by
  have hfirst := hproper.1
    (huntCellForestCorner requests first firstSide)
  have hsecond := hproper.1
    (huntCellForestCorner requests second secondSide)
  rw [huntCellForestCorner_target] at hfirst hsecond
  constructor
  · intro heq
    calc
      colour (huntCellForestPort requests first firstSide) =
          colour (huntCellForestCorner requests first firstSide) := hfirst
      _ = colour (huntCellForestCorner requests second secondSide) := heq
      _ = colour (huntCellForestPort requests second secondSide) :=
        hsecond.symm
  · intro heq
    calc
      colour (huntCellForestCorner requests first firstSide) =
          colour (huntCellForestPort requests first firstSide) := hfirst.symm
      _ = colour (huntCellForestPort requests second secondSide) := heq
      _ = colour (huntCellForestCorner requests second secondSide) := hsecond

/-- The same equality stated on the exact per-cell product obtained
from the forest colouring equivalence. -/
theorem huntForest_cornerEquality_iff_localBoundary
    (requests : List ((ℕ × ℕ) × Bool))
    (colour : CellColouring (huntCellForestCode requests))
    (first second : Fin requests.length)
    (firstSide secondSide : Fin 4) :
    colour.1 (huntCellForestCorner requests first firstSide) =
        colour.1 (huntCellForestCorner requests second secondSide) ↔
      (huntForestProperColouringEquiv requests colour).huntBoundary
          requests first firstSide =
        (huntForestProperColouringEquiv requests colour).huntBoundary
          requests second secondSide := by
  simpa only [huntForestProperColouringEquiv_boundary] using
    huntForest_cornerEquality_iff_portEquality requests
      first second firstSide secondSide colour.1 colour.2

/-- The numeric site printed for a checked source request has the
same proper-colouring equality as its two literal forest ports. Cell
validity is explicit so this theorem also applies to new diagonal
request families without changing the south/east writer. -/
theorem graphHuntSignalSite_colour_iff_ports
    (graph : NumberedThreeColouringGraph)
    (request : NumberedThreeColouringPhysicalSignalJoinFoldProgram.SignalRequest)
    (hfirst : request.2.1 ∈
      NumberedThreeColouringHalfMatrixSchedule.halfMatrixCells
        graph.vertexCount)
    (hsecond : request.2.2 ∈
      NumberedThreeColouringHalfMatrixSchedule.halfMatrixCells
        graph.vertexCount)
    (colour : Fin (huntCellForestCode
      (NumberedThreeColouringHalfMatrixSchedule.graphHalfMatrixScheduleProgram.run
        graph)).dartCount → Fin 3) :
    let requests :=
      NumberedThreeColouringHalfMatrixSchedule.graphHalfMatrixScheduleProgram.run
        graph
    let first := graphHuntCellFin graph request.2.1 hfirst
    let second := graphHuntCellFin graph request.2.2 hsecond
    let site := graphHuntSignalSite graph request
    ∀ (left : Fin (huntCellForestCode requests).dartCount)
      (right : Fin (huntCellForestCode requests).dartCount),
      left.val = site.1 → right.val = site.2 →
      ProperThreeColouring (huntCellForestCode requests) colour →
      (colour left = colour right ↔
        colour (huntCellForestPort requests first
          (if request.1 then 3 else 2)) =
          colour (huntCellForestPort requests second
            (if request.1 then 1 else 0))) := by
  intro requests first second site left right hleft hright hproper
  have hsites := graphHuntSignalSite_eq_forestCorners
    graph request hfirst hsecond
  change site =
      ((huntCellForestCorner requests first
        (if request.1 then 3 else 2)).val,
       (huntCellForestCorner requests second
        (if request.1 then 1 else 0)).val) at hsites
  have hleftCorner : left =
      huntCellForestCorner requests first
        (if request.1 then 3 else 2) := by
    apply Fin.ext
    exact hleft.trans (congrArg Prod.fst hsites)
  have hrightCorner : right =
      huntCellForestCorner requests second
        (if request.1 then 1 else 0) := by
    apply Fin.ext
    exact hright.trans (congrArg Prod.snd hsites)
  rw [hleftCorner, hrightCorner]
  exact huntForest_cornerEquality_iff_portEquality
    requests first second
      (if request.1 then 3 else 2)
      (if request.1 then 1 else 0) colour hproper

/-- The south/east adjacency predicate on the exact independent cell
colourings. The first side is E or S; the second is W or N. -/
def HuntSouthEastBoundaryEqualities
    (graph : NumberedThreeColouringGraph)
    (family : ProperCellTables
      (huntCellBlockCodes
        (graphHalfMatrixScheduleProgram.run graph))) : Prop :=
  ∀ request (hrequest : request ∈ graphSignalRequests graph),
    let valid := graphHuntSignalRequest_validCells graph request hrequest
    let first := graphHuntCellFin graph request.2.1 valid.1
    let second := graphHuntCellFin graph request.2.2 valid.2
    family.huntBoundary
        (graphHalfMatrixScheduleProgram.run graph) first
        (if request.1 then 3 else 2) =
      family.huntBoundary
        (graphHalfMatrixScheduleProgram.run graph) second
        (if request.1 then 1 else 0)

/-- All fixed-carrier corner equalities printed by the current
south/east writer are exactly the corresponding local cell boundary
equalities, after the literal forest colouring split. This theorem
does not add the still-required diagonal turns. -/
theorem graphHuntSignalTypedSites_iff_localBoundaries
    (graph : NumberedThreeColouringGraph)
    (colour : CellColouring
      (huntCellForestCode
        (graphHalfMatrixScheduleProgram.run graph))) :
    (∀ site ∈ graphHuntSignalTypedSites graph,
        colour.1 site.1 = colour.1 site.2) ↔
      HuntSouthEastBoundaryEqualities graph
        (huntForestProperColouringEquiv
          (graphHalfMatrixScheduleProgram.run graph) colour) := by
  constructor
  · intro hsites request hrequest
    let valid := graphHuntSignalRequest_validCells graph request hrequest
    let first := graphHuntCellFin graph request.2.1 valid.1
    let second := graphHuntCellFin graph request.2.2 valid.2
    have hnumeric : graphHuntSignalSite graph request ∈
        graphHuntSignalSites graph := by
      unfold graphHuntSignalSites
      exact List.mem_map.mpr ⟨request, hrequest, rfl⟩
    rw [graphHuntSignalTypedSites_values] at hnumeric
    obtain ⟨site, hsite, hvals⟩ := List.mem_map.mp hnumeric
    have hport := graphHuntSignalSite_colour_iff_ports
      graph request valid.1 valid.2 colour.1
      site.1 site.2 (congrArg Prod.fst hvals)
      (congrArg Prod.snd hvals) colour.2
    have hterminal := hport.mp (hsites site hsite)
    simpa only [HuntSouthEastBoundaryEqualities,
      huntForestProperColouringEquiv_boundary] using hterminal
  · intro hbound site hsite
    have hnumeric : (site.1.val, site.2.val) ∈
        graphHuntSignalSites graph := by
      rw [graphHuntSignalTypedSites_values]
      exact List.mem_map.mpr ⟨site, hsite, rfl⟩
    unfold graphHuntSignalSites at hnumeric
    obtain ⟨request, hrequest, hvals⟩ :=
      List.mem_map.mp hnumeric
    let valid := graphHuntSignalRequest_validCells graph request hrequest
    have hport := graphHuntSignalSite_colour_iff_ports
      graph request valid.1 valid.2 colour.1
      site.1 site.2 (congrArg Prod.fst hvals.symm)
      (congrArg Prod.snd hvals.symm) colour.2
    apply hport.mpr
    simpa only [HuntSouthEastBoundaryEqualities,
      huntForestProperColouringEquiv_boundary] using
      hbound request hrequest

end Undec.Core.Holant.Problem
