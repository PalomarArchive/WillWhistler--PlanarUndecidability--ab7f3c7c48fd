module

public import Undec.Core.Holant.Source.MapDisjointSumJoin
public import Undec.Core.Holant.Source.MapVertexCornerFaceMerge

/-!
# The shared face after attaching two map components

If selected corners of two connected plane maps lie on displayed old
faces, their first vertex identification merges those faces.  All old
ports on them remain accessible from one face in the attached map.
This is the face-level resource for the next clause-port join.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

namespace MapCode

/-- Forward form of the disjoint-sum face intertwiner. -/
theorem disjointSum_face_intertwines_forward
    (left right : MapCode)
    (hleft : left.WellFormed) (hright : right.WellFormed)
    (dart : Fin left.dartCount ⊕ Fin right.dartCount) :
    finSumFinEquiv
        ((Equiv.Perm.sumCongr
          (left.facePermutation hleft)
          (right.facePermutation hright)) dart) =
      (left.disjointSum right).facePermutation
        (left.disjointSum_wellFormed right hleft hright)
          (finSumFinEquiv dart) := by
  apply finSumFinEquiv.symm.injective
  rw [Equiv.symm_apply_apply,
    left.disjointSum_face_intertwines right hleft hright]
  simp

/-- Every left port on the chosen left face and right port on the
chosen right face lie on one face after the cross-component join. -/
theorem disjointSum_join_sameFace_of_oldFaces
    (left right : MapCode)
    (hleft : left.WellFormed) (hright : right.WellFormed)
    (first leftPort : Fin left.dartCount)
    (second rightPort : Fin right.dartCount)
    (hleftFace : (left.facePermutation hleft).SameCycle
      leftPort (left.rotation first))
    (hrightFace : (right.facePermutation hright).SameCycle
      rightPort (right.rotation second)) :
    (((left.disjointSum right).joinVertexCorners
        (finSumFinEquiv (Sum.inl first))
        (finSumFinEquiv (Sum.inr second))).facePermutation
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
  have hseparate :
      ¬ (summed.facePermutation hsum).SameCycle
        (summed.rotation firstDart)
        (summed.rotation secondDart) := by
    rw [left.disjointSum_rotation_left right first,
      left.disjointSum_rotation_right right second]
    exact left.disjointSum_not_sameFace_left_right right
      hleft hright _ _
  have hleftSum :
      (summed.facePermutation hsum).SameCycle
        (finSumFinEquiv (Sum.inl leftPort))
        (summed.rotation firstDart) := by
    rw [left.disjointSum_rotation_left right first]
    exact (Permutation.sameCycle_congr finSumFinEquiv
      (left.disjointSum_face_intertwines_forward right hleft hright)
      (Sum.inl leftPort)
      (Sum.inl (left.rotation first))).1
        ((Permutation.sameCycle_sumCongr_inl
          (left.facePermutation hleft)
          (right.facePermutation hright)
          leftPort (left.rotation first)).2 hleftFace)
  have hrightSum :
      (summed.facePermutation hsum).SameCycle
        (finSumFinEquiv (Sum.inr rightPort))
        (summed.rotation secondDart) := by
    rw [left.disjointSum_rotation_right right second]
    exact (Permutation.sameCycle_congr finSumFinEquiv
      (left.disjointSum_face_intertwines_forward right hleft hright)
      (Sum.inr rightPort)
      (Sum.inr (right.rotation second))).1
        ((Permutation.sameCycle_sumCongr_inr
          (left.facePermutation hleft)
          (right.facePermutation hright)
          rightPort (right.rotation second)).2 hrightFace)
  exact summed.joinVertexCorners_sameFace_of_faceMerge hsum
    firstDart secondDart
    (finSumFinEquiv (Sum.inl leftPort))
    (finSumFinEquiv (Sum.inr rightPort))
    hseparate hleftSum hrightSum

end MapCode

end Undec.Core.Holant.Source
