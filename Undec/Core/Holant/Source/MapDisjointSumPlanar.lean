module

public import Undec.Core.Holant.Source.MapDisjointSumJoin
public import Undec.Core.Holant.Source.MapEulerBound

/-!
# Componentwise planarity of numbered disjoint sums

This is the reusable componentwise planarity law for physical strip
stages. No connectedness or choice of an outer face is implied.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

namespace MapCode

theorem disjointSum_rotation_fixed_left
    (left right : MapCode) (dart : Fin left.dartCount)
    (hfixed : left.rotation dart = dart) :
    (left.disjointSum right).rotation
        (finSumFinEquiv (Sum.inl dart)) =
      finSumFinEquiv (Sum.inl dart) := by
  rw [left.disjointSum_rotation_left right dart, hfixed]

theorem disjointSum_rotation_fixed_right
    (left right : MapCode) (dart : Fin right.dartCount)
    (hfixed : right.rotation dart = dart) :
    (left.disjointSum right).rotation
        (finSumFinEquiv (Sum.inr dart)) =
      finSumFinEquiv (Sum.inr dart) := by
  rw [left.disjointSum_rotation_right right dart, hfixed]

theorem disjointSum_isPlanar
    (left right : MapCode)
    (hleft : left.IsPlanar) (hright : right.IsPlanar) :
    (left.disjointSum right).IsPlanar := by
  have hsum : (left.disjointSum right).WellFormed :=
    left.disjointSum_wellFormed right hleft.1 hright.1
  apply ((left.disjointSum right).isPlanar_iff_componentEulerMeasure_eq_zero hsum).mpr
  have hl := (left.isPlanar_iff_componentEulerMeasure_eq_zero hleft.1).mp hleft
  have hr := (right.isPlanar_iff_componentEulerMeasure_eq_zero hright.1).mp hright
  unfold MapCode.componentEulerMeasure at hl hr ⊢
  rw [left.disjointSum_componentCount right hleft.1 hright.1,
    left.disjointSum_eulerCharacteristic right hleft.1 hright.1]
  omega

end MapCode

end Undec.Core.Holant.Source
