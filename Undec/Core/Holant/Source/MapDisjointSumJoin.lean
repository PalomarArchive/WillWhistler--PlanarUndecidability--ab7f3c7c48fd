module

public import Undec.Core.Holant.Source.MapDisjointSumComponents
public import Undec.Core.Holant.Source.CombinatorialComponents

/-!
# Joining one vertex from each of two plane maps

Disjoint union has two components and Euler characteristic four.  A
rotation-target swap at one dart of each component identifies those two
vertices.  It merges one vertex cycle and one face cycle, and joins the
two connected components; the result is a connected plane map with no
new edge.  The operation is a first attachment step for a clause cell.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

namespace MapCode

/-- Different summands are in different generated components. -/
theorem disjointSum_not_connected_left_right
    (left right : MapCode)
    (hleft : left.WellFormed) (hright : right.WellFormed)
    (first : Fin left.dartCount) (second : Fin right.dartCount) :
    ¬ ((left.disjointSum right).componentPermutationSystem
      (left.disjointSum_wellFormed right hleft hright)).Connected
        (finSumFinEquiv (Sum.inl first))
        (finSumFinEquiv (Sum.inr second)) := by
  rw [left.disjointSum_connected_iff right hleft hright]
  simp [PermutationSystem.SumConnectedRel]

/-- Different summands cannot lie in one old rotation cycle. -/
theorem disjointSum_not_sameVertex_left_right
    (left right : MapCode)
    (hleft : left.WellFormed) (hright : right.WellFormed)
    (first : Fin left.dartCount) (second : Fin right.dartCount) :
    ¬ ((left.disjointSum right).rotationPermutation
      (left.disjointSum_wellFormed right hleft hright)).SameCycle
        (finSumFinEquiv (Sum.inl first))
        (finSumFinEquiv (Sum.inr second)) := by
  intro hsame
  exact left.disjointSum_not_connected_left_right right hleft hright
    first second
    (((left.disjointSum right).componentPermutationSystem
      (left.disjointSum_wellFormed right hleft hright)).connected_of_left_sameCycle
      hsame)

/-- The face permutation of a disjoint sum is simultaneously relabelled
to the neutral sum of the two original face permutations. -/
theorem disjointSum_face_intertwines
    (left right : MapCode)
    (hleft : left.WellFormed) (hright : right.WellFormed)
    (dart : Fin (left.dartCount + right.dartCount)) :
    finSumFinEquiv.symm
        (((left.disjointSum right).facePermutation
          (left.disjointSum_wellFormed right hleft hright)) dart) =
      (Equiv.Perm.sumCongr
        (left.facePermutation hleft)
        (right.facePermutation hright))
          (finSumFinEquiv.symm dart) := by
  obtain ⟨point, rfl⟩ := finSumFinEquiv.surjective dart
  cases point with
  | inl old =>
      simpa only [Equiv.symm_apply_apply,
        Equiv.Perm.sumCongr_apply, Sum.map_inl] using
        congrArg finSumFinEquiv.symm
          (left.disjointSum_facePermutation_left right hleft hright old)
  | inr old =>
      simpa only [Equiv.symm_apply_apply,
        Equiv.Perm.sumCongr_apply, Sum.map_inr] using
        congrArg finSumFinEquiv.symm
          (left.disjointSum_facePermutation_right right hleft hright old)

/-- The face cycles of the two tagged summands are separate. -/
theorem disjointSum_not_sameFace_left_right
    (left right : MapCode)
    (hleft : left.WellFormed) (hright : right.WellFormed)
    (first : Fin left.dartCount) (second : Fin right.dartCount) :
    ¬ ((left.disjointSum right).facePermutation
      (left.disjointSum_wellFormed right hleft hright)).SameCycle
        (finSumFinEquiv (Sum.inl first))
        (finSumFinEquiv (Sum.inr second)) := by
  intro hsame
  have hmapped :=
    (Permutation.sameCycle_congr finSumFinEquiv.symm
      (left.disjointSum_face_intertwines right hleft hright)
      (finSumFinEquiv (Sum.inl first))
      (finSumFinEquiv (Sum.inr second))).1 hsame
  have hmapped' :
      (Equiv.Perm.sumCongr (left.facePermutation hleft)
        (right.facePermutation hright)).SameCycle
          (Sum.inl first) (Sum.inr second) := by
    simpa only [Equiv.symm_apply_apply] using hmapped
  exact (Permutation.not_sameCycle_sumCongr_inl_inr
    (left.facePermutation hleft)
    (right.facePermutation hright) first second) hmapped'

/-- One component means all darts are connected, provided the map is
well formed. This is the converse needed after a cross-component swap. -/
theorem connected_of_componentCount_eq_one
    (code : MapCode) (hwell : code.WellFormed)
    (hcount : code.componentCount = 1) :
    code.Connected := by
  have hcard : Nat.card code.ComponentQuotient = 1 := by
    rwa [← code.componentCount_eq_natCard_componentQuotient hwell]
  haveI : Subsingleton code.ComponentQuotient :=
    (Nat.card_eq_one_iff_unique.mp hcard).1
  intro source target
  apply (code.mem_reachableFrom_iff_eqvGen hwell source target).2
  exact Quotient.exact (Subsingleton.elim
    (⟦source⟧ : code.ComponentQuotient) ⟦target⟧)

/-- Attaching two connected plane maps at one vertex preserves
planarity.  The selected darts are on different old components, so the
rotation swap merges one old vertex and one old face simultaneously. -/
theorem disjointSum_joinVertexCorners_isPlane
    (left right : MapCode)
    (hleft : left.IsPlane) (hright : right.IsPlane)
    (first : Fin left.dartCount) (second : Fin right.dartCount) :
    ((left.disjointSum right).joinVertexCorners
      (finSumFinEquiv (Sum.inl first))
      (finSumFinEquiv (Sum.inr second))).IsPlane := by
  let summed := left.disjointSum right
  let firstDart : Fin summed.dartCount :=
    finSumFinEquiv (Sum.inl first)
  let secondDart : Fin summed.dartCount :=
    finSumFinEquiv (Sum.inr second)
  let hsum := left.disjointSum_wellFormed right hleft.1 hright.1
  let joined := summed.joinVertexCorners firstDart secondDart
  let hjoined := summed.joinVertexCorners_wellFormed hsum
    firstDart secondDart
  have hseparateVertex :
      ¬ (summed.rotationPermutation hsum).SameCycle
        firstDart secondDart :=
    left.disjointSum_not_sameVertex_left_right right
      hleft.1 hright.1 first second
  have hseparateComponent :
      ¬ (summed.componentPermutationSystem hsum).Connected
        (summed.rotation firstDart)
        (summed.rotation secondDart) := by
    have hfirst : summed.rotation firstDart =
        finSumFinEquiv (Sum.inl (left.rotation first)) :=
      left.disjointSum_rotation_left right first
    have hsecond : summed.rotation secondDart =
        finSumFinEquiv (Sum.inr (right.rotation second)) :=
      left.disjointSum_rotation_right right second
    rw [hfirst, hsecond]
    exact left.disjointSum_not_connected_left_right right
      hleft.1 hright.1 _ _
  have hseparateFace :
      ¬ (summed.facePermutation hsum).SameCycle
        (summed.rotation firstDart)
        (summed.rotation secondDart) := by
    rw [left.disjointSum_rotation_left right first,
      left.disjointSum_rotation_right right second]
    exact left.disjointSum_not_sameFace_left_right right
      hleft.1 hright.1 _ _
  have hv : joined.vertexCount + 1 = summed.vertexCount :=
    summed.joinVertexCorners_vertexCount_add_one hsum
      firstDart secondDart hseparateVertex
  have hf : joined.faceCount + 1 = summed.faceCount := by
    rw [joined.faceCount_eq_orbitCount hjoined,
      summed.faceCount_eq_orbitCount hsum,
      summed.joinVertexCorners_facePermutation hsum
        firstDart secondDart]
    exact Permutation.orbitCount_swap_mul_of_not_sameCycle
      hseparateFace
  have hsumComponents : summed.componentCount = 2 := by
    rw [left.disjointSum_componentCount right hleft.1 hright.1,
      left.componentCount_eq_one_of_connected hleft.2.2.1 hleft.2.1,
      right.componentCount_eq_one_of_connected hright.2.2.1 hright.2.1]
  have hjoinedComponents : joined.componentCount + 1 =
      summed.componentCount := by
    rw [← joined.componentPermutationSystem_componentCount hjoined,
      ← summed.componentPermutationSystem_componentCount hsum,
      summed.joinVertexCorners_componentSystem hsum
        firstDart secondDart]
    exact (summed.componentPermutationSystem hsum)
      |>.componentCount_swapLeft_add_one_of_not_connected
        hseparateComponent
  have hjoinedCount : joined.componentCount = 1 := by omega
  have hsumEuler : summed.eulerCharacteristic = 4 := by
    rw [left.disjointSum_eulerCharacteristic right hleft.1 hright.1,
      hleft.2.2.2, hright.2.2.2]
    norm_num
  have heuler : joined.eulerCharacteristic = 2 := by
    simp only [eulerCharacteristic, joined,
      joinVertexCorners_edgeCount] at *
    omega
  exact ⟨hjoined, hleft.2.1.trans_le (by simp [disjointSum]),
    connected_of_componentCount_eq_one joined hjoined hjoinedCount,
    heuler⟩

end MapCode

end Undec.Core.Holant.Source
