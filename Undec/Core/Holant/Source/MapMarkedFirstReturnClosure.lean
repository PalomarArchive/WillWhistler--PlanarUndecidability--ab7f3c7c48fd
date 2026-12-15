module

public import Undec.Core.Holant.Source.MapMarkedFirstReturnForest

/-!
# Closure of marked first-return ports under disjoint sums

The first-return relation alone does not say its endpoint is marked.
The concrete Hunt cell port sets have that property, and it is
preserved by every numbered disjoint-sum step.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.MarkedFirstReturnMap

def MarkedClosed (data : MarkedFirstReturnMap) : Prop :=
  ∀ dart ∈ data.marked, data.next dart ∈ data.marked

theorem disjointSum_markedClosed
    (left right : MarkedFirstReturnMap)
    (hleft : left.MarkedClosed) (hright : right.MarkedClosed) :
    (left.disjointSum right).MarkedClosed := by
  intro dart hdart
  change dart ∈
    (MapCode.disjointSumDartEquiv left.code right.code) ''
      Undec.Core.Holant.Source.Permutation.sumMarked
        left.marked right.marked at hdart
  obtain ⟨old, hold, rfl⟩ := hdart
  change
    transportPerm (MapCode.disjointSumDartEquiv left.code right.code)
      (Equiv.Perm.sumCongr left.next right.next)
        ((MapCode.disjointSumDartEquiv left.code right.code) old) ∈
      (MapCode.disjointSumDartEquiv left.code right.code) ''
        Undec.Core.Holant.Source.Permutation.sumMarked
          left.marked right.marked
  rw [transportPerm_apply]
  refine ⟨(Equiv.Perm.sumCongr left.next right.next) old, ?_, rfl⟩
  cases old with
  | inl point => exact hleft point hold
  | inr point => exact hright point hold

theorem disjointSumList_markedClosed
    (head : MarkedFirstReturnMap) (tail : List MarkedFirstReturnMap)
    (hhead : head.MarkedClosed)
    (htail : ∀ item ∈ tail, item.MarkedClosed) :
    (head.disjointSumList tail).MarkedClosed := by
  induction tail generalizing head with
  | nil => exact hhead
  | cons first rest ih =>
      change ((head.disjointSum first).disjointSumList rest).MarkedClosed
      apply ih
      · exact head.disjointSum_markedClosed first hhead
          (htail first (by simp))
      · intro item hitem
        exact htail item (by simp [hitem])

end Undec.Core.Holant.Source.MarkedFirstReturnMap
