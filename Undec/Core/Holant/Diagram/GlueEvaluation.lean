module

public import Undec.Core.Holant.Diagram.GlueEvaluationClosed
public import Undec.Core.Holant.Diagram.GlueEvaluationOpen

/-!
# Evaluation of semantic pair gluing

Both possible pair-gluing branches evaluate to the same boundary
contraction. The closed branch produces a free circle; the distinct-edge
branch selects the value of the newly rewired edge. The theorem is valid for
every finite domain, including the empty domain.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.HalfEdge

universe u

variable {R : Type u} {domainCardinality : ℕ}
variable {Boundary : Type} [Fintype Boundary] [DecidableEq Boundary]

/-- Semantic pair gluing is exactly contraction of the two corresponding
boundary positions. -/
theorem evaluate_gluePair [CommSemiring R]
    (diagram : HalfEdge R domainCardinality Boundary)
    (first second : Boundary) (hdistinct : first ≠ second)
    (boundaryAssignment :
      SurvivingBoundary Boundary first second → Domain domainCardinality) :
    (diagram.gluePair first second hdistinct).evaluate
        boundaryAssignment =
      contractBoundaryPair diagram.evaluate first second
        boundaryAssignment := by
  unfold gluePair
  split
  · rename_i hclosed
    exact evaluate_gluePairClosed
      diagram first second hdistinct hclosed boundaryAssignment
  · rename_i hopen
    exact evaluate_gluePairOpen
      diagram first second hdistinct hopen boundaryAssignment

end Undec.Core.Holant.Diagram.HalfEdge
