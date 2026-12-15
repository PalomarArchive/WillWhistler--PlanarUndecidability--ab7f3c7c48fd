module

public import Undec.Core.Holant.Source.MapDisjointSumJoin
public import Undec.Core.Holant.Source.PermutationSwapOrbitSeparation

/-!
# Unselected vertices remain distinct after first map attachment

The first cross-component rotation swap merges the selected vertices.
A right-hand vertex outside the chosen right vertex cannot become the
same vertex as any left-hand port.  This supplies the distinct-vertex
premise for a second clause-port join without assuming a colouring.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

namespace MapCode

/-- Restriction of a summed rotation orbit to the left dart interval. -/
theorem disjointSum_sameVertex_left_iff
    (left right : MapCode)
    (hleft : left.WellFormed) (hright : right.WellFormed)
    (first second : Fin left.dartCount) :
    ((left.disjointSum right).rotationPermutation
      (left.disjointSum_wellFormed right hleft hright)).SameCycle
        (finSumFinEquiv (Sum.inl first))
        (finSumFinEquiv (Sum.inl second)) ↔
      (left.rotationPermutation hleft).SameCycle first second := by
  let hIso := left.disjointSumComponentIsomorphism right hleft hright
  have hTransport := Permutation.sameCycle_congr
    finSumFinEquiv.symm hIso.left_commutes
    (finSumFinEquiv (Sum.inl first))
    (finSumFinEquiv (Sum.inl second))
  have hTransport' :
      ((left.disjointSum right).rotationPermutation
        (left.disjointSum_wellFormed right hleft hright)).SameCycle
          (finSumFinEquiv (Sum.inl first))
          (finSumFinEquiv (Sum.inl second)) ↔
        (Equiv.Perm.sumCongr (left.rotationPermutation hleft)
          (right.rotationPermutation hright)).SameCycle
            (Sum.inl first) (Sum.inl second) := by
    convert hTransport using 1 <;>
      simp only [Equiv.symm_apply_apply,
        componentPermutationSystem, PermutationSystem.sum]
    rfl
  exact hTransport'.trans
    (Permutation.sameCycle_sumCongr_inl
      (left.rotationPermutation hleft)
      (right.rotationPermutation hright) first second)

/-- Restriction of a summed rotation orbit to the right dart interval. -/
theorem disjointSum_sameVertex_right_iff
    (left right : MapCode)
    (hleft : left.WellFormed) (hright : right.WellFormed)
    (first second : Fin right.dartCount) :
    ((left.disjointSum right).rotationPermutation
      (left.disjointSum_wellFormed right hleft hright)).SameCycle
        (finSumFinEquiv (Sum.inr first))
        (finSumFinEquiv (Sum.inr second)) ↔
      (right.rotationPermutation hright).SameCycle first second := by
  let hIso := left.disjointSumComponentIsomorphism right hleft hright
  have hTransport := Permutation.sameCycle_congr
    finSumFinEquiv.symm hIso.left_commutes
    (finSumFinEquiv (Sum.inr first))
    (finSumFinEquiv (Sum.inr second))
  have hTransport' :
      ((left.disjointSum right).rotationPermutation
        (left.disjointSum_wellFormed right hleft hright)).SameCycle
          (finSumFinEquiv (Sum.inr first))
          (finSumFinEquiv (Sum.inr second)) ↔
        (Equiv.Perm.sumCongr (left.rotationPermutation hleft)
          (right.rotationPermutation hright)).SameCycle
            (Sum.inr first) (Sum.inr second) := by
    convert hTransport using 1 <;>
      simp only [Equiv.symm_apply_apply,
        componentPermutationSystem, PermutationSystem.sum]
    rfl
  exact hTransport'.trans
    (Permutation.sameCycle_sumCongr_inr
      (left.rotationPermutation hleft)
      (right.rotationPermutation hright) first second)

/-- After the first attachment, an unselected right vertex remains
distinct from every left vertex, including the selected left vertex. -/
theorem disjointSum_join_not_sameVertex_left_right
    (left right : MapCode)
    (hleft : left.WellFormed) (hright : right.WellFormed)
    (first leftPort : Fin left.dartCount)
    (second rightPort : Fin right.dartCount)
    (hrightSeparate :
      ¬(right.rotationPermutation hright).SameCycle
        rightPort (right.rotation second)) :
    ¬ (((left.disjointSum right).joinVertexCorners
      (finSumFinEquiv (Sum.inl first))
      (finSumFinEquiv (Sum.inr second))).rotationPermutation
        ((left.disjointSum right).joinVertexCorners_wellFormed
          (left.disjointSum_wellFormed right hleft hright)
          (finSumFinEquiv (Sum.inl first))
          (finSumFinEquiv (Sum.inr second)))).SameCycle
            (finSumFinEquiv (Sum.inl leftPort))
            (finSumFinEquiv (Sum.inr rightPort)) := by
  let summed := left.disjointSum right
  let hsum := left.disjointSum_wellFormed right hleft hright
  let firstDart : Fin summed.dartCount :=
    finSumFinEquiv (Sum.inl first)
  let secondDart : Fin summed.dartCount :=
    finSumFinEquiv (Sum.inr second)
  have hfirstTarget : summed.rotation firstDart =
      finSumFinEquiv (Sum.inl (left.rotation first)) :=
    left.disjointSum_rotation_left right first
  have hsecondTarget : summed.rotation secondDart =
      finSumFinEquiv (Sum.inr (right.rotation second)) :=
    left.disjointSum_rotation_right right second
  have hselectedSeparate :
      ¬(summed.rotationPermutation hsum).SameCycle
        (summed.rotation firstDart)
        (summed.rotation secondDart) := by
    rw [hfirstTarget, hsecondTarget]
    exact left.disjointSum_not_sameVertex_left_right right
      hleft hright _ _
  have hleftAvoids :
      ¬(summed.rotationPermutation hsum).SameCycle
        (finSumFinEquiv (Sum.inl leftPort))
        (summed.rotation secondDart) := by
    rw [hsecondTarget]
    exact left.disjointSum_not_sameVertex_left_right right
      hleft hright _ _
  have hrightAvoids :
      ¬(summed.rotationPermutation hsum).SameCycle
        (finSumFinEquiv (Sum.inr rightPort))
        (summed.rotation secondDart) := by
    rw [hsecondTarget]
    exact fun hsame => hrightSeparate
      ((left.disjointSum_sameVertex_right_iff right
        hleft hright rightPort (right.rotation second)).1 hsame)
  have hportsSeparate :
      ¬(summed.rotationPermutation hsum).SameCycle
        (finSumFinEquiv (Sum.inl leftPort))
        (finSumFinEquiv (Sum.inr rightPort)) :=
    left.disjointSum_not_sameVertex_left_right right
      hleft hright leftPort rightPort
  rw [summed.joinVertexCorners_rotationPermutation hsum
    firstDart secondDart]
  exact Permutation.not_sameCycle_swap_mul_of_avoids_second
    (summed.rotationPermutation hsum)
    (summed.rotation firstDart)
    (summed.rotation secondDart)
    (finSumFinEquiv (Sum.inl leftPort))
    (finSumFinEquiv (Sum.inr rightPort))
    hselectedSeparate hleftAvoids hrightAvoids hportsSeparate

/-- A left vertex away from the selected left vertex stays distinct
from every right vertex after the cross-component join. -/
theorem disjointSum_join_not_sameVertex_left_right_of_left_avoids
    (left right : MapCode)
    (hleft : left.WellFormed) (hright : right.WellFormed)
    (first leftPort : Fin left.dartCount)
    (second rightPort : Fin right.dartCount)
    (hleftSeparate :
      ¬(left.rotationPermutation hleft).SameCycle
        leftPort (left.rotation first)) :
    ¬ (((left.disjointSum right).joinVertexCorners
      (finSumFinEquiv (Sum.inl first))
      (finSumFinEquiv (Sum.inr second))).rotationPermutation
        ((left.disjointSum right).joinVertexCorners_wellFormed
          (left.disjointSum_wellFormed right hleft hright)
          (finSumFinEquiv (Sum.inl first))
          (finSumFinEquiv (Sum.inr second)))).SameCycle
            (finSumFinEquiv (Sum.inl leftPort))
            (finSumFinEquiv (Sum.inr rightPort)) := by
  let summed := left.disjointSum right
  let hsum := left.disjointSum_wellFormed right hleft hright
  let firstDart : Fin summed.dartCount :=
    finSumFinEquiv (Sum.inl first)
  let secondDart : Fin summed.dartCount :=
    finSumFinEquiv (Sum.inr second)
  have hfirstTarget : summed.rotation firstDart =
      finSumFinEquiv (Sum.inl (left.rotation first)) :=
    left.disjointSum_rotation_left right first
  have hsecondTarget : summed.rotation secondDart =
      finSumFinEquiv (Sum.inr (right.rotation second)) :=
    left.disjointSum_rotation_right right second
  have hselectedSeparate :
      ¬(summed.rotationPermutation hsum).SameCycle
        (summed.rotation firstDart)
        (summed.rotation secondDart) := by
    rw [hfirstTarget, hsecondTarget]
    exact left.disjointSum_not_sameVertex_left_right right
      hleft hright _ _
  have hleftAvoids :
      ¬(summed.rotationPermutation hsum).SameCycle
        (finSumFinEquiv (Sum.inl leftPort))
        (summed.rotation firstDart) := by
    rw [hfirstTarget]
    exact fun hsame => hleftSeparate
      ((left.disjointSum_sameVertex_left_iff right
        hleft hright leftPort (left.rotation first)).1 hsame)
  have hrightAvoids :
      ¬(summed.rotationPermutation hsum).SameCycle
        (finSumFinEquiv (Sum.inr rightPort))
        (summed.rotation firstDart) := by
    rw [hfirstTarget]
    intro hsame
    exact (left.disjointSum_not_sameVertex_left_right right
      hleft hright _ _) hsame.symm
  have hportsSeparate :
      ¬(summed.rotationPermutation hsum).SameCycle
        (finSumFinEquiv (Sum.inl leftPort))
        (finSumFinEquiv (Sum.inr rightPort)) :=
    left.disjointSum_not_sameVertex_left_right right
      hleft hright leftPort rightPort
  rw [summed.joinVertexCorners_rotationPermutation hsum
    firstDart secondDart]
  exact Permutation.not_sameCycle_swap_mul_of_avoids_first
    (summed.rotationPermutation hsum)
    (summed.rotation firstDart)
    (summed.rotation secondDart)
    (finSumFinEquiv (Sum.inl leftPort))
    (finSumFinEquiv (Sum.inr rightPort))
    hselectedSeparate hleftAvoids hrightAvoids hportsSeparate

/-- Old distinct left vertices remain distinct after joining one
left vertex to an independent right component. -/
theorem disjointSum_join_not_sameVertex_left_left
    (left right : MapCode)
    (hleft : left.WellFormed) (hright : right.WellFormed)
    (first leftPort rightPort : Fin left.dartCount)
    (second : Fin right.dartCount)
    (hseparate :
      ¬(left.rotationPermutation hleft).SameCycle
        leftPort rightPort) :
    ¬ (((left.disjointSum right).joinVertexCorners
      (finSumFinEquiv (Sum.inl first))
      (finSumFinEquiv (Sum.inr second))).rotationPermutation
        ((left.disjointSum right).joinVertexCorners_wellFormed
          (left.disjointSum_wellFormed right hleft hright)
          (finSumFinEquiv (Sum.inl first))
          (finSumFinEquiv (Sum.inr second)))).SameCycle
            (finSumFinEquiv (Sum.inl leftPort))
            (finSumFinEquiv (Sum.inl rightPort)) := by
  let summed := left.disjointSum right
  let hsum := left.disjointSum_wellFormed right hleft hright
  let firstDart : Fin summed.dartCount :=
    finSumFinEquiv (Sum.inl first)
  let secondDart : Fin summed.dartCount :=
    finSumFinEquiv (Sum.inr second)
  have hselectedSeparate :
      ¬(summed.rotationPermutation hsum).SameCycle
        (summed.rotation firstDart)
        (summed.rotation secondDart) := by
    rw [left.disjointSum_rotation_left right first,
      left.disjointSum_rotation_right right second]
    exact left.disjointSum_not_sameVertex_left_right right
      hleft hright _ _
  have hleftAvoids :
      ¬(summed.rotationPermutation hsum).SameCycle
        (finSumFinEquiv (Sum.inl leftPort))
        (summed.rotation secondDart) := by
    rw [left.disjointSum_rotation_right right second]
    exact left.disjointSum_not_sameVertex_left_right right
      hleft hright _ _
  have hrightAvoids :
      ¬(summed.rotationPermutation hsum).SameCycle
        (finSumFinEquiv (Sum.inl rightPort))
        (summed.rotation secondDart) := by
    rw [left.disjointSum_rotation_right right second]
    exact left.disjointSum_not_sameVertex_left_right right
      hleft hright _ _
  have hportsSeparate :
      ¬(summed.rotationPermutation hsum).SameCycle
        (finSumFinEquiv (Sum.inl leftPort))
        (finSumFinEquiv (Sum.inl rightPort)) :=
    fun hsame => hseparate
      ((left.disjointSum_sameVertex_left_iff right
        hleft hright leftPort rightPort).1 hsame)
  rw [summed.joinVertexCorners_rotationPermutation hsum
    firstDart secondDart]
  exact Permutation.not_sameCycle_swap_mul_of_avoids_second
    (summed.rotationPermutation hsum)
    (summed.rotation firstDart)
    (summed.rotation secondDart)
    (finSumFinEquiv (Sum.inl leftPort))
    (finSumFinEquiv (Sum.inl rightPort))
    hselectedSeparate hleftAvoids hrightAvoids hportsSeparate

end MapCode

end Undec.Core.Holant.Source
