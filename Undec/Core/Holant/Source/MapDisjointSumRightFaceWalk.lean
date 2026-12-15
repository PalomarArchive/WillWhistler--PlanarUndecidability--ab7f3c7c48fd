module

public import Undec.Core.Holant.Source.MapDisjointSumFaceWalkLift

/-!
# Right-summand face walks in a numbered map sum

The existing left-summand iterate law has the symmetric right form.
It transports a literal ordered outer-face tour through nested map
sums without invoking a planarity theorem.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.MapCode

theorem disjointSum_faceRotation_iterate_right
    (left right : MapCode)
    (start : Fin right.dartCount) (count : ℕ) :
    ((left.disjointSum right).faceRotation^[count])
        (finSumFinEquiv (Sum.inr start)) =
      finSumFinEquiv (Sum.inr
        ((right.faceRotation^[count]) start)) := by
  induction count with
  | zero => rfl
  | succ count ih =>
      have hiter := Function.iterate_succ_apply'
        (left.disjointSum right).faceRotation count
        (finSumFinEquiv (Sum.inr start))
      have hstep := left.disjointSum_faceRotation_right right
        ((right.faceRotation^[count]) start)
      have hnew := congrArg
        (left.disjointSum right).faceRotation ih
      have hright := Function.iterate_succ_apply'
        right.faceRotation count start
      exact hiter.trans
        (hnew.trans (hstep.trans
          (congrArg (fun dart => finSumFinEquiv (Sum.inr dart))
            hright.symm)))

end Undec.Core.Holant.Source.MapCode
