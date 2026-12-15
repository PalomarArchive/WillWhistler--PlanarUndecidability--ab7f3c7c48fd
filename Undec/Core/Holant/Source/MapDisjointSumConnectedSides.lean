module

public import Undec.Core.Holant.Source.MapDisjointSumComponents

/-!
# Component connectivity within either side of a map sum

The exact disjoint-sum component isomorphism specializes to a direct
if-and-only-if on tagged left or right darts. It is useful for
inductively classifying isolated stationary strip wires.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.MapCode

theorem disjointSum_connected_left_iff
    (left right : MapCode)
    (hleft : left.WellFormed) (hright : right.WellFormed)
    (first second : Fin left.dartCount) :
    ((left.disjointSum right).componentPermutationSystem
      (left.disjointSum_wellFormed right hleft hright)).Connected
        (finSumFinEquiv (Sum.inl first))
        (finSumFinEquiv (Sum.inl second)) ↔
      (left.componentPermutationSystem hleft).Connected
        first second := by
  simpa only [Equiv.symm_apply_apply,
    PermutationSystem.SumConnectedRel] using
    left.disjointSum_connected_iff right hleft hright
      (finSumFinEquiv (Sum.inl first))
      (finSumFinEquiv (Sum.inl second))

theorem disjointSum_connected_right_iff
    (left right : MapCode)
    (hleft : left.WellFormed) (hright : right.WellFormed)
    (first second : Fin right.dartCount) :
    ((left.disjointSum right).componentPermutationSystem
      (left.disjointSum_wellFormed right hleft hright)).Connected
        (finSumFinEquiv (Sum.inr first))
        (finSumFinEquiv (Sum.inr second)) ↔
      (right.componentPermutationSystem hright).Connected
        first second := by
  simpa only [Equiv.symm_apply_apply,
    PermutationSystem.SumConnectedRel] using
    left.disjointSum_connected_iff right hleft hright
      (finSumFinEquiv (Sum.inr first))
      (finSumFinEquiv (Sum.inr second))

end Undec.Core.Holant.Source.MapCode
