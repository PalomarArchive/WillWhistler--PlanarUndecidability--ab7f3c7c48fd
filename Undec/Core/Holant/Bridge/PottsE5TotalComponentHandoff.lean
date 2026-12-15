module

public import Undec.Core.Holant.Problem.FiniteMultigraphActiveComponents
public import Undec.Core.Holant.Bridge.PottsE5GlobalTwoRegularCompleteConditional

/-!
# E5 handoff from total selected components

Uniform selected half-edge degree two covers every vertex, so the
active selected components are exactly the total selected components.
The remaining component equation can therefore use the ordinary
component count of the official sorted occurrence graph.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open scoped Classical

private theorem EdgeOccurrenceGraph.incident_of_selectedHalfEdgeDegree_eq_two
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
    (graph : EdgeOccurrenceGraph V E) (selected : Finset E)
    (vertex : V)
    (hdegree : graph.selectedHalfEdgeDegree selected vertex = 2) :
    graph.incidentTo selected vertex := by
  have hcard : (graph.selectedDartsAt selected vertex).card = 2 := by
    rw [graph.selectedDartsAt_card_eq_selectedHalfEdgeDegree, hdegree]
  obtain ⟨⟨edge, side⟩, hdart⟩ :=
    Finset.card_pos.mp (by omega :
      0 < (graph.selectedDartsAt selected vertex).card)
  obtain ⟨hedge, hendpoint⟩ :=
    (graph.mem_selectedDartsAt_iff selected vertex edge side).mp hdart
  refine ⟨edge, hedge, ?_⟩
  cases side with
  | false => exact Or.inl (by simpa using hendpoint)
  | true => exact Or.inr (by simpa using hendpoint)

/-- The remaining E5 geometric facts, stated using total components
of the official sorted occurrence graph for each canonical phase. -/
def RadialE5TotalComponentGeometry : Prop :=
  ∀ (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount)),
    (∀ vertex,
      (planarPottsSortedOccurrenceGraph
        (radialSourceE5Input source k hk)).selectedHalfEdgeDegree
          (radialE5EdgesOfVerticalTiles source k hk verticalTiles) vertex = 2) ∧
    (planarPottsSortedOccurrenceGraph
      (radialSourceE5Input source k hk)).componentCount
        (radialE5EdgesOfVerticalTiles source k hk verticalTiles) =
      (planarPottsSelectedPortSystem source
        (planarPottsSortedSelectedDarts source
          (radialE5SourceSortedSelection source verticalTiles))
        k).componentCount

theorem radialE5GlobalTwoRegularGeometry_of_totalComponentGeometry
    (hgeometry : RadialE5TotalComponentGeometry) :
    RadialE5GlobalTwoRegularGeometry := by
  intro source k hk verticalTiles
  obtain ⟨hdegree, hcount⟩ := hgeometry source k hk verticalTiles
  let graph := planarPottsSortedOccurrenceGraph
    (radialSourceE5Input source k hk)
  let selected := radialE5EdgesOfVerticalTiles source k hk verticalTiles
  have hincident : ∀ vertex, graph.incidentTo selected vertex := by
    intro vertex
    exact graph.incident_of_selectedHalfEdgeDegree_eq_two
      selected vertex (hdegree vertex)
  constructor
  · intro vertex _
    exact hdegree vertex
  · rw [graph.activeComponents_card_eq_componentCount_of_all_incident
      selected hincident]
    exact hcount

end Undec.Core.Holant.Problem

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem

theorem planarQColouringsSharpPComplete_of_totalComponentGeometry
    (q : ℕ) (hq : 4 ≤ q) (presentation : Presentation q)
    (hgeometry : RadialE5TotalComponentGeometry) :
    PlanarQColouringsSharpPComplete q :=
  planarQColouringsSharpPComplete_of_globalTwoRegularGeometry
    q hq presentation
    (radialE5GlobalTwoRegularGeometry_of_totalComponentGeometry hgeometry)

theorem qFixedPositivePotts_isSharpPHard_of_totalComponentGeometry
    {q : ℕ} (hq : 4 ≤ q) (P : Presentation q)
    (hpalette : P.palette = Potts.qFixedPalette q (1 : P.K))
    (hgeometry : RadialE5TotalComponentGeometry) :
    IsSharpPHard P :=
  qFixedPositivePotts_isSharpPHard_of_globalTwoRegularGeometry
    hq P hpalette
    (radialE5GlobalTwoRegularGeometry_of_totalComponentGeometry hgeometry)

end Undec.Core.Holant.Bridge
