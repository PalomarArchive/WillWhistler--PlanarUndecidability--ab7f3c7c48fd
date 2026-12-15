module

public import Undec.Core.Holant.Problem.FiniteMultigraphBridgeRank
public import Undec.Core.Holant.Problem.PlanarPottsFlowBridgeVanishing

/-!
# Flow cancellation at a degree-one vertex

A unique selected nonloop edge at a vertex raises graphic rank in
every subset of the other selected edges. The two corresponding
inclusion-exclusion terms cancel, so that selected graph contributes
zero to the flow-support coefficient.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.EdgeOccurrenceGraph

variable {V E : Type*}

/-- A selected graph with a degree-one vertex has zero intrinsic
flow coefficient, independently of the integer flow parameter. -/
theorem flowSupportCoefficient_eq_zero_of_degreeOne
    [Fintype V] [Fintype E] [DecidableEq E]
    (graph : EdgeOccurrenceGraph V E)
    (q : ℤ) (selected : Finset E) (edge : E) (leaf : V)
    (hedge : edge ∈ selected)
    (hends :
      (graph.source edge = leaf ∧ graph.target edge ≠ leaf) ∨
        (graph.target edge = leaf ∧ graph.source edge ≠ leaf))
    (hunique : ∀ other ∈ selected,
      graph.source other = leaf ∨ graph.target other = leaf →
        other = edge) :
    flowSupportCoefficient q graph.graphicRank selected = 0 := by
  exact Undec.Core.Holant.Problem.flowSupportCoefficient_eq_zero_of_bridge
    q graph.graphicRank selected edge hedge
    (fun subset hsubset =>
      graph.graphicRank_insert_eq_add_one_of_degreeOne
        selected edge leaf hends hunique subset hsubset)

end Undec.Core.Holant.Problem.EdgeOccurrenceGraph
