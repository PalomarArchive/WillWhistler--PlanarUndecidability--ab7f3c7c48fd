module

public import Undec.Core.Holant.Problem.FiniteMultigraphGlobalTwoRegularFlow

/-!
# Active selected components when every vertex is incident

The active-component count used by the global two-regular flow theorem
agrees with the ordinary selected component count when the selected
edges cover every vertex.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.EdgeOccurrenceGraph

open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] [DecidableEq E] in
theorem activeComponents_eq_univ_of_all_incident
    (graph : EdgeOccurrenceGraph V E) (selected : Finset E)
    (hincident : ∀ vertex : V, graph.incidentTo selected vertex) :
    graph.activeComponents selected = Finset.univ := by
  ext component
  simp only [Finset.mem_univ, iff_true]
  induction component using Quotient.inductionOn with
  | _ vertex =>
      obtain ⟨edge, hedge, hends⟩ := hincident vertex
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, edge, hedge, ?_⟩
      rcases hends with hsource | htarget
      · simp [hsource]
      · have hpair := graph.selected_edge_source_target_same_component
          selected edge hedge
        simpa [htarget] using hpair

omit [Fintype E] [DecidableEq E] in
theorem activeComponents_card_eq_componentCount_of_all_incident
    (graph : EdgeOccurrenceGraph V E) (selected : Finset E)
    (hincident : ∀ vertex : V, graph.incidentTo selected vertex) :
    (graph.activeComponents selected).card =
      graph.componentCount selected := by
  rw [graph.activeComponents_eq_univ_of_all_incident selected hincident]
  simp [componentCount]

end Undec.Core.Holant.Problem.EdgeOccurrenceGraph
