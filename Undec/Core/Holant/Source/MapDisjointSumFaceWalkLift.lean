module

public import Undec.Core.Holant.Source.MapDisjointSumJoinFaceWalk
public import Undec.Core.Holant.Source.MapFaceCycleIterate

/-!
# Literal face walks in a disjoint map summand

An old numbered face arc lifts pointwise into the left or right dart
interval of a disjoint map. A clause corridor may therefore be stated
directly on the public ambient face table, then checked against the
finite target schedule on the joined carrier.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

namespace MapCode

/-- Include a left dart in the dart numbering of the disjoint sum. -/
def liftLeftDart
    (left right : MapCode) (dart : Fin left.dartCount) :
    Fin (left.dartCount + right.dartCount) :=
  finSumFinEquiv (Sum.inl dart)

theorem disjointSum_faceRotation_iterate_left
    (left right : MapCode)
    (start : Fin left.dartCount) (count : ℕ) :
    ((left.disjointSum right).faceRotation^[count])
        (liftLeftDart left right start) =
      liftLeftDart left right
        ((left.faceRotation^[count]) start) := by
  induction count with
  | zero => rfl
  | succ count ih =>
      have hiter := Function.iterate_succ_apply'
        (left.disjointSum right).faceRotation count
        (liftLeftDart left right start)
      have hstep := left.disjointSum_faceRotation_left right
        ((left.faceRotation^[count]) start)
      have hnew := congrArg
        (left.disjointSum right).faceRotation ih
      have hright := Function.iterate_succ_apply'
        left.faceRotation count start
      exact hiter.trans
        (hnew.trans (hstep.trans
          (congrArg (liftLeftDart left right) hright.symm)))

theorem disjointSum_facePermutation_pow_left
    (left right : MapCode)
    (hleft : left.WellFormed) (hright : right.WellFormed)
    (start : Fin left.dartCount) (count : ℕ) :
    (((left.disjointSum right).facePermutation
      (left.disjointSum_wellFormed right hleft hright)) ^ count)
        (liftLeftDart left right start) =
      liftLeftDart left right
        (((left.facePermutation hleft) ^ count) start) := by
  change ((left.disjointSum right).faceRotation^[count])
      (liftLeftDart left right start) =
    liftLeftDart left right
      ((left.faceRotation^[count]) start)
  exact left.disjointSum_faceRotation_iterate_left right start count

end MapCode

end Undec.Core.Holant.Source
