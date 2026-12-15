module

public import Undec.Core.Holant.Problem.FiniteMultigraphSeriesRank
public import Undec.Core.Holant.Problem.PlanarPottsCanonicalOrbitGraph

/-!
# Edge-occurrence graph of a public Potts plane map

The canonical rotation-orbit printer already gives an ordered list of
graph edge occurrences. This adapter uses its list index as the edge
type for the series-rank interface, retaining loops and parallel
entries. The comparison between selected dart-component quotients and
selected graph-component quotients is proved downstream in
`PlanarPottsSelectedGraphQuotient`.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- The exact graph on which E5's abstract series-rank lemma will be
instantiated. Both endpoints come from the existing canonical orbit
edge list; no simplicity or looplessness condition is inserted. -/
noncomputable def planarPottsOccurrenceGraph
    (input : PlanarPottsInput) :
    EdgeOccurrenceGraph
      (Fin (planarPottsCanonicalVertexCount input))
      (Fin (planarPottsCanonicalEdges input).length) where
  source edge := (planarPottsCanonicalEdges input)[edge].1
  target edge := (planarPottsCanonicalEdges input)[edge].2

theorem planarPottsOccurrenceGraph_source
    (input : PlanarPottsInput)
    (edge : Fin (planarPottsCanonicalEdges input).length) :
    (planarPottsOccurrenceGraph input).source edge =
      (planarPottsCanonicalEdges input)[edge].1 := rfl

theorem planarPottsOccurrenceGraph_target
    (input : PlanarPottsInput)
    (edge : Fin (planarPottsCanonicalEdges input).length) :
    (planarPottsOccurrenceGraph input).target edge =
      (planarPottsCanonicalEdges input)[edge].2 := rfl

end Undec.Core.Holant.Problem
