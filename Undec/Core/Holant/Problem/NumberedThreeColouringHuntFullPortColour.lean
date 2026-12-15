module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntForestPortColour
public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntFullJoinFoldProgram

/-!
# All Hunt fixed-carrier join sites read local cell ports

This adds the diagonal turns to the south/east port bridge. Every
equality is stated on the exact fixed carrier of the public writer.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHalfMatrixGlueSchedule
open NumberedThreeColouringHuntCellTablesProgram

/-- A scheduled turn has two actual cells in the lower triangle. -/
theorem graphHuntDiagonalTurn_validCells
    (graph : NumberedThreeColouringGraph)
    (pair : (ℕ × ℕ) × (ℕ × ℕ))
    (hpair : pair ∈ diagonalTurns graph.vertexCount) :
    pair.1 ∈ halfMatrixCells graph.vertexCount ∧
      pair.2 ∈ halfMatrixCells graph.vertexCount := by
  obtain ⟨cell, hfiltered, hvalue⟩ := List.mem_map.mp hpair
  obtain ⟨hcell, hcondition⟩ := List.mem_filter.mp hfiltered
  simp only [decide_eq_true_eq] at hcondition
  have hbound : cell.1 + 1 < graph.vertexCount := hcondition.2
  rcases pair with ⟨first, second⟩
  obtain ⟨hfirst, hsecond⟩ := Prod.mk.inj hvalue
  subst first
  subst second
  exact ⟨(halfMatrixCells_mem_iff graph.vertexCount
    (cell.1 + 1) cell.1).mpr ⟨by omega, hbound⟩, hcell⟩

/-- A numeric diagonal site equates precisely the north and east
ports of its two source cells, for a proper forest colouring. -/
theorem graphHuntDiagonalTurnSite_colour_iff_ports
    (graph : NumberedThreeColouringGraph)
    (pair : (ℕ × ℕ) × (ℕ × ℕ))
    (hfirst : pair.1 ∈ halfMatrixCells graph.vertexCount)
    (hsecond : pair.2 ∈ halfMatrixCells graph.vertexCount)
    (colour : Fin (huntCellForestCode
      (graphHalfMatrixScheduleProgram.run graph)).dartCount → Fin 3)
    (left right : Fin (huntCellForestCode
      (graphHalfMatrixScheduleProgram.run graph)).dartCount)
    (hleft : left.val = (graphHuntDiagonalTurnSite graph pair).1)
    (hright : right.val = (graphHuntDiagonalTurnSite graph pair).2)
    (hproper : ProperThreeColouring
      (huntCellForestCode (graphHalfMatrixScheduleProgram.run graph)) colour) :
    colour left = colour right ↔
      colour (huntCellForestPort
        (graphHalfMatrixScheduleProgram.run graph)
        (graphHuntCellFin graph pair.1 hfirst) 1) =
      colour (huntCellForestPort
        (graphHalfMatrixScheduleProgram.run graph)
        (graphHuntCellFin graph pair.2 hsecond) 2) := by
  have hsites := graphHuntDiagonalTurnSite_eq_forestCorners
    graph pair hfirst hsecond
  dsimp only at hsites
  have hleftCorner : left =
      huntCellForestCorner (graphHalfMatrixScheduleProgram.run graph)
        (graphHuntCellFin graph pair.1 hfirst) 1 := by
    apply Fin.ext
    exact hleft.trans (congrArg Prod.fst hsites)
  have hrightCorner : right =
      huntCellForestCorner (graphHalfMatrixScheduleProgram.run graph)
        (graphHuntCellFin graph pair.2 hsecond) 2 := by
    apply Fin.ext
    exact hright.trans (congrArg Prod.snd hsites)
  rw [hleftCorner, hrightCorner]
  exact huntForest_cornerEquality_iff_portEquality _ _ _ 1 2 colour hproper

/-- The diagonal north/east resource required by the source graph. -/
def HuntDiagonalBoundaryEqualities
    (graph : NumberedThreeColouringGraph)
    (family : ProperCellTables
      (huntCellBlockCodes (graphHalfMatrixScheduleProgram.run graph))) : Prop :=
  ∀ pair (hpair : pair ∈ diagonalTurns graph.vertexCount),
    let valid := graphHuntDiagonalTurn_validCells graph pair hpair
    family.huntBoundary
      (graphHalfMatrixScheduleProgram.run graph)
      (graphHuntCellFin graph pair.1 valid.1) 1 =
    family.huntBoundary
      (graphHalfMatrixScheduleProgram.run graph)
      (graphHuntCellFin graph pair.2 valid.2) 2

/-- The public south/east/turn site word imposes exactly its three
families of literal W/N/E/S equalities on the forest product. -/
theorem graphHuntFullTypedSites_iff_localBoundaries
    (graph : NumberedThreeColouringGraph)
    (colour : CellColouring
      (huntCellForestCode (graphHalfMatrixScheduleProgram.run graph))) :
    (∀ site ∈ graphHuntFullTypedSites graph,
        colour.1 site.1 = colour.1 site.2) ↔
      HuntSouthEastBoundaryEqualities graph
          (huntForestProperColouringEquiv
            (graphHalfMatrixScheduleProgram.run graph) colour) ∧
      HuntDiagonalBoundaryEqualities graph
          (huntForestProperColouringEquiv
            (graphHalfMatrixScheduleProgram.run graph) colour) := by
  constructor
  · intro hsites
    constructor
    · intro request hrequest
      let valid := graphHuntSignalRequest_validCells graph request hrequest
      have hnumeric : graphHuntSignalSite graph request ∈
          graphHuntFullSites graph := by
        apply List.mem_append.mpr
        left
        exact List.mem_map.mpr ⟨request, hrequest, rfl⟩
      rw [graphHuntFullTypedSites_values] at hnumeric
      obtain ⟨site, hsite, hvals⟩ := List.mem_map.mp hnumeric
      have hport := graphHuntSignalSite_colour_iff_ports
        graph request valid.1 valid.2 colour.1
        site.1 site.2 (congrArg Prod.fst hvals)
        (congrArg Prod.snd hvals) colour.2
      simpa only [HuntSouthEastBoundaryEqualities,
        huntForestProperColouringEquiv_boundary] using
        hport.mp (hsites site hsite)
    · intro pair hpair
      let valid := graphHuntDiagonalTurn_validCells graph pair hpair
      have hnumeric : graphHuntDiagonalTurnSite graph pair ∈
          graphHuntFullSites graph := by
        apply List.mem_append.mpr
        right
        exact List.mem_map.mpr ⟨pair, hpair, rfl⟩
      rw [graphHuntFullTypedSites_values] at hnumeric
      obtain ⟨site, hsite, hvals⟩ := List.mem_map.mp hnumeric
      have hport := graphHuntDiagonalTurnSite_colour_iff_ports
        graph pair valid.1 valid.2 colour.1 site.1 site.2
        (congrArg Prod.fst hvals) (congrArg Prod.snd hvals)
        colour.2
      simpa only [HuntDiagonalBoundaryEqualities,
        huntForestProperColouringEquiv_boundary] using
        hport.mp (hsites site hsite)
  · rintro ⟨hsignal, hturn⟩ site hsite
    have hnumeric : (site.1.val, site.2.val) ∈
        graphHuntFullSites graph := by
      rw [graphHuntFullTypedSites_values]
      exact List.mem_map.mpr ⟨site, hsite, rfl⟩
    rcases List.mem_append.mp hnumeric with hsignalSite | hturnSite
    · obtain ⟨request, hrequest, hvals⟩ :=
        List.mem_map.mp hsignalSite
      let valid := graphHuntSignalRequest_validCells graph request hrequest
      have hport := graphHuntSignalSite_colour_iff_ports
        graph request valid.1 valid.2 colour.1 site.1 site.2
        (congrArg Prod.fst hvals.symm)
        (congrArg Prod.snd hvals.symm) colour.2
      apply hport.mpr
      simpa only [HuntSouthEastBoundaryEqualities,
        huntForestProperColouringEquiv_boundary] using
        hsignal request hrequest
    · obtain ⟨pair, hpair, hvals⟩ :=
        List.mem_map.mp hturnSite
      let valid := graphHuntDiagonalTurn_validCells graph pair hpair
      have hport := graphHuntDiagonalTurnSite_colour_iff_ports
        graph pair valid.1 valid.2 colour.1 site.1 site.2
        (congrArg Prod.fst hvals.symm)
        (congrArg Prod.snd hvals.symm) colour.2
      apply hport.mpr
      simpa only [HuntDiagonalBoundaryEqualities,
        huntForestProperColouringEquiv_boundary] using
        hturn pair hpair

end Undec.Core.Holant.Problem
