module

public import Undec.Core.Holant.Problem.PlanarThreeColouringBooleanCrossoverCornerNW

/-!
# Northeast physical corner of the Boolean crossing

The second corner joins the north dark frame and the east light frame.
Its spare ordered gray/black pair remains on the exterior face.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

def booleanCrossNEFirst : MapCode :=
  (booleanCrossNWCode.disjointSum booleanCrossCornerCode).joinVertexCorners
    (finSumFinEquiv (Sum.inl (⟨188, by decide⟩ : Fin 652)))
    (finSumFinEquiv (Sum.inr (⟨3, by decide⟩ : Fin 28)))

theorem booleanCrossNEFirst_isPlane : booleanCrossNEFirst.IsPlane := by
  exact booleanCrossNWCode.disjointSum_joinVertexCorners_isPlane
    booleanCrossCornerCode booleanCrossNWCode_isPlane
      booleanCrossCornerCode_isPlane
        ⟨188, by decide⟩ ⟨3, by decide⟩

def booleanCrossNESecond : MapCode :=
  booleanCrossNEFirst.joinVertexCorners
    ⟨193, by decide⟩ ⟨676, by decide⟩

theorem booleanCrossNESecond_sites_separate :
    ¬(booleanCrossNEFirst.rotationPermutation
      booleanCrossNEFirst_isPlane.1).SameCycle
        (⟨193, by decide⟩ : Fin booleanCrossNEFirst.dartCount)
        (⟨676, by decide⟩ : Fin booleanCrossNEFirst.dartCount) := by
  intro hsame
  let darts : Finset (Fin booleanCrossNEFirst.dartCount) :=
      {⟨653, by decide⟩, ⟨676, by decide⟩,
        ⟨654, by decide⟩, ⟨666, by decide⟩}
  have hseparate :
      ¬(booleanCrossNEFirst.rotationPermutation
        booleanCrossNEFirst_isPlane.1).SameCycle
          (⟨676, by decide⟩ : Fin booleanCrossNEFirst.dartCount)
          (⟨193, by decide⟩ : Fin booleanCrossNEFirst.dartCount) := by
    apply booleanCrossNEFirst.not_sameVertex_of_closedFinset
      booleanCrossNEFirst_isPlane.1 _ _ darts
    · decide
    · intro dart hdart
      simp only [darts, Finset.mem_insert, Finset.mem_singleton] at hdart
      rcases hdart with h | h | h | h
      all_goals subst dart; decide
    · decide
  exact hseparate hsame.symm

theorem booleanCrossNESecond_isPlane : booleanCrossNESecond.IsPlane := by
  apply booleanCrossNEFirst.joinVertexCorners_isPlane
    booleanCrossNEFirst_isPlane ⟨193, by decide⟩ ⟨676, by decide⟩
  · exact booleanCrossNESecond_sites_separate
  · apply booleanCrossNEFirst.sameFace_of_faceRotation_iterate
      booleanCrossNEFirst_isPlane.1 47
    rfl

def booleanCrossNEThird : MapCode :=
  booleanCrossNESecond.joinVertexCorners
    ⟨430, by decide⟩ ⟨678, by decide⟩

theorem booleanCrossNEThird_sites_separate :
    ¬(booleanCrossNESecond.rotationPermutation
      booleanCrossNESecond_isPlane.1).SameCycle
        (⟨430, by decide⟩ : Fin booleanCrossNESecond.dartCount)
        (⟨678, by decide⟩ : Fin booleanCrossNESecond.dartCount) := by
  intro hsame
  let darts : Finset (Fin booleanCrossNESecond.dartCount) :=
      {⟨677, by decide⟩, ⟨678, by decide⟩}
  have hseparate :
      ¬(booleanCrossNESecond.rotationPermutation
        booleanCrossNESecond_isPlane.1).SameCycle
          (⟨678, by decide⟩ : Fin booleanCrossNESecond.dartCount)
          (⟨430, by decide⟩ : Fin booleanCrossNESecond.dartCount) := by
    apply booleanCrossNESecond.not_sameVertex_of_closedFinset
      booleanCrossNESecond_isPlane.1 _ _ darts
    · decide
    · intro dart hdart
      simp only [darts, Finset.mem_insert, Finset.mem_singleton] at hdart
      rcases hdart with h | h
      all_goals subst dart; decide
    · decide
  exact hseparate hsame.symm

theorem booleanCrossNEThird_isPlane : booleanCrossNEThird.IsPlane := by
  apply booleanCrossNESecond.joinVertexCorners_isPlane
    booleanCrossNESecond_isPlane ⟨430, by decide⟩ ⟨678, by decide⟩
  · exact booleanCrossNEThird_sites_separate
  · apply booleanCrossNESecond.sameFace_of_faceRotation_iterate
      booleanCrossNESecond_isPlane.1 41
    rfl

def booleanCrossNECode : MapCode :=
  booleanCrossNEThird.joinVertexCorners
    ⟨382, by decide⟩ ⟨661, by decide⟩

theorem booleanCrossNECode_sites_separate :
    ¬(booleanCrossNEThird.rotationPermutation
      booleanCrossNEThird_isPlane.1).SameCycle
        (⟨382, by decide⟩ : Fin booleanCrossNEThird.dartCount)
        (⟨661, by decide⟩ : Fin booleanCrossNEThird.dartCount) := by
  intro hsame
  let darts : Finset (Fin booleanCrossNEThird.dartCount) :=
      {⟨661, by decide⟩, ⟨662, by decide⟩, ⟨674, by decide⟩}
  have hseparate :
      ¬(booleanCrossNEThird.rotationPermutation
        booleanCrossNEThird_isPlane.1).SameCycle
          (⟨661, by decide⟩ : Fin booleanCrossNEThird.dartCount)
          (⟨382, by decide⟩ : Fin booleanCrossNEThird.dartCount) := by
    apply booleanCrossNEThird.not_sameVertex_of_closedFinset
      booleanCrossNEThird_isPlane.1 _ _ darts
    · decide
    · intro dart hdart
      simp only [darts, Finset.mem_insert, Finset.mem_singleton] at hdart
      rcases hdart with h | h | h
      all_goals subst dart; decide
    · decide
  exact hseparate hsame.symm

theorem booleanCrossNECode_isPlane : booleanCrossNECode.IsPlane := by
  apply booleanCrossNEThird.joinVertexCorners_isPlane
    booleanCrossNEThird_isPlane ⟨382, by decide⟩ ⟨661, by decide⟩
  · exact booleanCrossNECode_sites_separate
  · apply booleanCrossNEThird.sameFace_of_faceRotation_iterate
      booleanCrossNEThird_isPlane.1 36
    rfl

theorem booleanCrossNECode_dartCount :
    booleanCrossNECode.dartCount = 680 := by rfl

def booleanCrossNEOuterFaceWalk : Fin 36 → Fin 680 := ![
  18, 37, 649, 626, 628, 173, 170, 189, 656, 658, 660,
  325, 322, 341, 344, 436, 427, 4, 576, 583, 531, 528,
  535, 477, 474, 493, 496, 588, 579, 6, 120, 127, 75,
  72, 79, 21]

theorem booleanCrossNEOuterFaceWalk_injective :
    Function.Injective booleanCrossNEOuterFaceWalk := by decide

theorem booleanCrossNEOuterFaceWalk_step (index : Fin 36) :
    booleanCrossNECode.faceRotation
      (booleanCrossNEOuterFaceWalk index) =
        booleanCrossNEOuterFaceWalk (index + 1) := by
  fin_cases index <;> rfl

end Undec.Core.Holant.Problem
