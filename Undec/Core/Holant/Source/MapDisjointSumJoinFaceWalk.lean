module

public import Undec.Core.Holant.Source.MapDisjointSumJoinFace

/-!
# Right-summand face walks after first attachment

For the first cross-component vertex join, a right-summand face step
remains literal until it reaches the selected right rotation target.
This local table law lets a fixed clause's short outer-face paths be
transported into an arbitrary ambient map without expanding the
ambient rotation table.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

namespace MapCode

/-- The raw face successor of the numbered disjoint sum acts on the
right tagged interval as the old right face successor. -/
theorem disjointSum_faceRotation_right
    (left right : MapCode) (dart : Fin right.dartCount) :
    (left.disjointSum right).faceRotation
        (finSumFinEquiv (Sum.inr dart)) =
      finSumFinEquiv (Sum.inr (right.faceRotation dart)) := by
  simp [faceRotation, disjointSum, sumAction]

/-- The raw face successor also acts independently on the left
tagged interval before attachment. -/
theorem disjointSum_faceRotation_left
    (left right : MapCode) (dart : Fin left.dartCount) :
    (left.disjointSum right).faceRotation
        (finSumFinEquiv (Sum.inl dart)) =
      finSumFinEquiv (Sum.inl (left.faceRotation dart)) := by
  simp [faceRotation, disjointSum, sumAction]

/-- A left-summand face step avoiding the selected left target is
unchanged by the first cross-component join. -/
theorem disjointSum_join_faceRotation_left_of_ne
    (left right : MapCode)
    (first dart : Fin left.dartCount)
    (second : Fin right.dartCount)
    (havoid : left.faceRotation dart ≠ left.rotation first) :
    ((left.disjointSum right).joinVertexCorners
      (finSumFinEquiv (Sum.inl first))
      (finSumFinEquiv (Sum.inr second))).faceRotation
        (finSumFinEquiv (Sum.inl dart)) =
      finSumFinEquiv (Sum.inl (left.faceRotation dart)) := by
  change Equiv.swap
      ((left.disjointSum right).rotation
        (finSumFinEquiv (Sum.inl first)))
      ((left.disjointSum right).rotation
        (finSumFinEquiv (Sum.inr second)))
      ((left.disjointSum right).faceRotation
        (finSumFinEquiv (Sum.inl dart))) =
    finSumFinEquiv (Sum.inl (left.faceRotation dart))
  rw [left.disjointSum_rotation_left right first,
    left.disjointSum_rotation_right right second,
    left.disjointSum_faceRotation_left right dart]
  have hnotLeft :
      finSumFinEquiv
          (Sum.inl (left.faceRotation dart) :
            Fin left.dartCount ⊕ Fin right.dartCount) ≠
        finSumFinEquiv
          (Sum.inl (left.rotation first) :
            Fin left.dartCount ⊕ Fin right.dartCount) := by
    intro heq
    exact havoid (Sum.inl.inj (finSumFinEquiv.injective heq))
  have hnotRight :
      finSumFinEquiv (Sum.inl (left.faceRotation dart)) ≠
        finSumFinEquiv (Sum.inr (right.rotation second)) := by
    intro heq
    exact Sum.inl_ne_inr (finSumFinEquiv.injective heq)
  exact Equiv.swap_apply_of_ne_of_ne hnotLeft hnotRight

/-- Before the chosen right face target is reached, the first
cross-component join leaves every displayed right face step intact. -/
theorem disjointSum_join_faceRotation_right_of_ne
    (left right : MapCode)
    (first : Fin left.dartCount)
    (second dart : Fin right.dartCount)
    (havoid : right.faceRotation dart ≠ right.rotation second) :
    ((left.disjointSum right).joinVertexCorners
      (finSumFinEquiv (Sum.inl first))
      (finSumFinEquiv (Sum.inr second))).faceRotation
        (finSumFinEquiv (Sum.inr dart)) =
      finSumFinEquiv (Sum.inr (right.faceRotation dart)) := by
  change Equiv.swap
      ((left.disjointSum right).rotation
        (finSumFinEquiv (Sum.inl first)))
      ((left.disjointSum right).rotation
        (finSumFinEquiv (Sum.inr second)))
      ((left.disjointSum right).faceRotation
        (finSumFinEquiv (Sum.inr dart))) =
    finSumFinEquiv (Sum.inr (right.faceRotation dart))
  rw [left.disjointSum_rotation_left right first,
    left.disjointSum_rotation_right right second,
    left.disjointSum_faceRotation_right right dart]
  have hnotLeft :
      finSumFinEquiv (Sum.inr (right.faceRotation dart)) ≠
        finSumFinEquiv (Sum.inl (left.rotation first)) := by
    intro heq
    exact Sum.inr_ne_inl (finSumFinEquiv.injective heq)
  have hnotRight :
      finSumFinEquiv
          (Sum.inr (right.faceRotation dart) :
            Fin left.dartCount ⊕ Fin right.dartCount) ≠
        finSumFinEquiv
          (Sum.inr (right.rotation second) :
            Fin left.dartCount ⊕ Fin right.dartCount) := by
    intro heq
    exact havoid (Sum.inr.inj (finSumFinEquiv.injective heq))
  exact Equiv.swap_apply_of_ne_of_ne hnotLeft hnotRight

/-- At the selected right face target, the first attachment crosses
from the right component to the selected left face target. -/
theorem disjointSum_join_faceRotation_right_at_selected
    (left right : MapCode)
    (first : Fin left.dartCount)
    (second dart : Fin right.dartCount)
    (hselected : right.faceRotation dart = right.rotation second) :
    ((left.disjointSum right).joinVertexCorners
      (finSumFinEquiv (Sum.inl first))
      (finSumFinEquiv (Sum.inr second))).faceRotation
        (finSumFinEquiv (Sum.inr dart)) =
      finSumFinEquiv (Sum.inl (left.rotation first)) := by
  change Equiv.swap
      ((left.disjointSum right).rotation
        (finSumFinEquiv (Sum.inl first)))
      ((left.disjointSum right).rotation
        (finSumFinEquiv (Sum.inr second)))
      ((left.disjointSum right).faceRotation
        (finSumFinEquiv (Sum.inr dart))) =
    finSumFinEquiv (Sum.inl (left.rotation first))
  rw [left.disjointSum_rotation_left right first,
    left.disjointSum_rotation_right right second,
    left.disjointSum_faceRotation_right right dart,
    hselected]
  exact Equiv.swap_apply_right _ _

end MapCode

end Undec.Core.Holant.Source
