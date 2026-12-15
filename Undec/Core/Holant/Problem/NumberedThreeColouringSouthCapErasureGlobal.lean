module

public import Undec.Core.Holant.Problem.NumberedThreeColouringSouthEastWestReturn

/-!
# Global east/west return after erasing north/south targets

The physical south packet swaps only north and south targets. Its
signal-return permutation alternates the N/S and E/W parts of the
four-port boundary. Consequently the exact first return to the E/W
set is the square of that permutation, on every crossing at once.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram

open Equiv Equiv.Perm
open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringPhysicalSignalJoinProgram

def southNorthSouthMarked (graph : NumberedThreeColouringGraph) :
    Set (SouthBoundary graph) :=
  {point | point.2 = crossingSignalPosition 1 ∨
    point.2 = crossingSignalPosition 3}

theorem southEastWestMarked_disjoint_northSouth
    (graph : NumberedThreeColouringGraph)
    (point : SouthBoundary graph)
    (hew : point ∈ southEastWestMarked graph)
    (hns : point ∈ southNorthSouthMarked graph) : False := by
  rcases hew with he | hw <;> rcases hns with hn | hs
  · exact (by decide : crossingSignalPosition (0 : Fin 4) ≠
      crossingSignalPosition (1 : Fin 4)) (he.symm.trans hn)
  · exact (by decide : crossingSignalPosition (0 : Fin 4) ≠
      crossingSignalPosition (3 : Fin 4)) (he.symm.trans hs)
  · exact (by decide : crossingSignalPosition (2 : Fin 4) ≠
      crossingSignalPosition (1 : Fin 4)) (hw.symm.trans hn)
  · exact (by decide : crossingSignalPosition (2 : Fin 4) ≠
      crossingSignalPosition (3 : Fin 4)) (hw.symm.trans hs)

private theorem swap_preserves_northSouth
    (graph : NumberedThreeColouringGraph)
    (first second point : SouthBoundary graph)
    (hfirst : first ∈ southNorthSouthMarked graph)
    (hsecond : second ∈ southNorthSouthMarked graph)
    (hpoint : point ∈ southNorthSouthMarked graph) :
    Equiv.swap first second point ∈ southNorthSouthMarked graph := by
  by_cases hfirstPoint : point = first
  · subst point
    simpa using hsecond
  by_cases hsecondPoint : point = second
  · subst point
    simpa using hfirst
  rw [Equiv.swap_apply_of_ne_of_ne hfirstPoint hsecondPoint]
  exact hpoint

theorem graphSouthBoundaryPacket_northSouthLabels
    (graph : NumberedThreeColouringGraph) :
    ∀ entry ∈ graphSouthBoundaryPacket graph,
      entry.2.1 ∈ southNorthSouthMarked graph ∧
      entry.2.2 ∈ southNorthSouthMarked graph := by
  intro entry hentry
  obtain ⟨index, _, rfl⟩ := List.mem_ofFn.mp hentry
  constructor
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem boundarySignalReturn_eastWest_to_northSouth
    (graph : NumberedThreeColouringGraph) :
    ∀ point ∈ southEastWestMarked graph,
      boundarySignalReturn
        (graphHalfMatrixScheduleProgram.run graph).length point ∈
          southNorthSouthMarked graph := by
  intro point hpoint
  rcases point with ⟨block, position⟩
  rcases hpoint with hwest | heast
  · change position = crossingSignalPosition 0 at hwest
    subst position
    rw [boundarySignalReturn_on_side]
    exact Or.inl rfl
  · change position = crossingSignalPosition 2 at heast
    subst position
    rw [boundarySignalReturn_on_side]
    exact Or.inr rfl

private theorem boundaryPermFold_eastWest_to_northSouth
    (graph : NumberedThreeColouringGraph)
    (start : Equiv.Perm (SouthBoundary graph))
    (packet : List ((SouthDart graph × SouthDart graph) ×
      (SouthBoundary graph × SouthBoundary graph)))
    (hlabels : ∀ entry ∈ packet,
      entry.2.1 ∈ southNorthSouthMarked graph ∧
      entry.2.2 ∈ southNorthSouthMarked graph)
    (hstart : ∀ point ∈ southEastWestMarked graph,
      start point ∈ southNorthSouthMarked graph) :
    ∀ point ∈ southEastWestMarked graph,
      FixedDartMap.boundaryPermFold start packet point ∈
        southNorthSouthMarked graph := by
  induction packet generalizing start with
  | nil =>
      simpa [FixedDartMap.boundaryPermFold] using hstart
  | cons entry rest ih =>
      change ∀ point ∈ southEastWestMarked graph,
        FixedDartMap.boundaryPermFold
          (Equiv.swap entry.2.1 entry.2.2 * start) rest point ∈
            southNorthSouthMarked graph
      apply ih
      · intro later hlater
        exact hlabels later (List.mem_cons_of_mem entry hlater)
      · intro point hpoint
        have hentry := hlabels entry (List.mem_cons_self ..)
        exact swap_preserves_northSouth graph _ _ _
          hentry.1 hentry.2 (hstart point hpoint)

theorem graphSouthBoundaryPacket_eastWest_to_northSouth
    (graph : NumberedThreeColouringGraph) :
    ∀ point ∈ southEastWestMarked graph,
      FixedDartMap.boundaryPermFold
        (boundarySignalReturn (graphHalfMatrixScheduleProgram.run graph).length)
        (graphSouthBoundaryPacket graph) point ∈
          southNorthSouthMarked graph := by
  exact boundaryPermFold_eastWest_to_northSouth graph
    (boundarySignalReturn
      (graphHalfMatrixScheduleProgram.run graph).length)
    (graphSouthBoundaryPacket graph)
    (graphSouthBoundaryPacket_northSouthLabels graph)
    (boundarySignalReturn_eastWest_to_northSouth graph)

theorem graphSouthBoundaryPacket_northSouth_to_eastWest
    (graph : NumberedThreeColouringGraph) :
    ∀ point ∈ southNorthSouthMarked graph,
      FixedDartMap.boundaryPermFold
        (boundarySignalReturn (graphHalfMatrixScheduleProgram.run graph).length)
        (graphSouthBoundaryPacket graph) point ∈
          southEastWestMarked graph := by
  intro point hpoint
  rcases point with ⟨block, position⟩
  rcases hpoint with hnorth | hsouth
  · change position = crossingSignalPosition 1 at hnorth
    subst position
    rw [graphSouthBoundaryPacket_north_to_east]
    exact Or.inr rfl
  · change position = crossingSignalPosition 3 at hsouth
    subst position
    rw [graphSouthBoundaryPacket_south_to_west]
    exact Or.inl rfl

theorem graphSouthBoundaryPacket_eastWest_firstReturn_square
    (graph : NumberedThreeColouringGraph) :
    let returned := FixedDartMap.boundaryPermFold
      (boundarySignalReturn (graphHalfMatrixScheduleProgram.run graph).length)
      (graphSouthBoundaryPacket graph)
    FirstReturnOnMarked returned (southEastWestMarked graph)
      (returned ^ 2) := by
  let returned := FixedDartMap.boundaryPermFold
    (boundarySignalReturn (graphHalfMatrixScheduleProgram.run graph).length)
    (graphSouthBoundaryPacket graph)
  dsimp only [FirstReturnOnMarked]
  intro point hpoint
  refine ⟨2, by decide, ?_, ?_⟩
  · rfl
  · intro step hpositive hshort
    have hstep : step = 1 := by omega
    subst step
    have hns := graphSouthBoundaryPacket_eastWest_to_northSouth
      graph point hpoint
    have hnot : returned point ∉ southEastWestMarked graph :=
      fun hew => southEastWestMarked_disjoint_northSouth graph _ hew hns
    simpa using hnot

theorem graphSouthBoundaryPacket_eastWest_square_closed
    (graph : NumberedThreeColouringGraph) :
    let returned := FixedDartMap.boundaryPermFold
      (boundarySignalReturn (graphHalfMatrixScheduleProgram.run graph).length)
      (graphSouthBoundaryPacket graph)
    ∀ point ∈ southEastWestMarked graph,
      (returned ^ 2) point ∈ southEastWestMarked graph := by
  let returned := FixedDartMap.boundaryPermFold
    (boundarySignalReturn (graphHalfMatrixScheduleProgram.run graph).length)
    (graphSouthBoundaryPacket graph)
  dsimp only
  intro point hpoint
  have hns := graphSouthBoundaryPacket_eastWest_to_northSouth
    graph point hpoint
  have hew := graphSouthBoundaryPacket_northSouth_to_eastWest
    graph (returned point) hns
  simpa [pow_succ', mul_apply] using hew

end Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram
