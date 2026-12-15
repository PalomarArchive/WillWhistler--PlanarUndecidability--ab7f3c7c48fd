module

public import Undec.Core.Holant.Problem.PlanarThreeColouringBooleanCrossoverCornerNE
public import Undec.Core.Holant.Source.MapFacePathCertificate

/-!
# Southeast physical corner of the Boolean crossing

The third corner joins the east light frame and south dark frame. The
four primary signals stay on one exterior face.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

def booleanCrossSEFirst : MapCode :=
  (booleanCrossNECode.disjointSum booleanCrossCornerCode).joinVertexCorners
    (finSumFinEquiv (Sum.inl (⟨340, by decide⟩ : Fin 680)))
    (finSumFinEquiv (Sum.inr (⟨26, by decide⟩ : Fin 28)))

theorem booleanCrossSEFirst_isPlane : booleanCrossSEFirst.IsPlane := by
  exact booleanCrossNECode.disjointSum_joinVertexCorners_isPlane
    booleanCrossCornerCode booleanCrossNECode_isPlane
      booleanCrossCornerCode_isPlane
        ⟨340, by decide⟩ ⟨26, by decide⟩

def booleanCrossSESecond : MapCode :=
  booleanCrossSEFirst.joinVertexCorners
    ⟨345, by decide⟩ ⟨689, by decide⟩

private def booleanCrossSEFirstPath : Fin 41 → Fin 708 := ![
  436, 427, 4, 576, 583, 531, 528, 535, 477, 474,
  493, 496, 588, 579, 6, 120, 127, 75, 72, 79, 21,
  18, 37, 649, 626, 628, 173, 170, 189, 656, 658,
  660, 325, 322, 341, 705, 682, 684, 686, 688, 690]

private theorem booleanCrossSEFirstPath_step (index : Fin 40) :
    booleanCrossSEFirst.faceRotation
      (booleanCrossSEFirstPath index.castSucc) =
        booleanCrossSEFirstPath index.succ := by
  fin_cases index <;> rfl

theorem booleanCrossSESecond_sites_separate :
    ¬(booleanCrossSEFirst.rotationPermutation
      booleanCrossSEFirst_isPlane.1).SameCycle
        (⟨345, by decide⟩ : Fin booleanCrossSEFirst.dartCount)
        (⟨689, by decide⟩ : Fin booleanCrossSEFirst.dartCount) := by
  intro hsame
  let darts : Finset (Fin booleanCrossSEFirst.dartCount) :=
      {⟨689, by decide⟩, ⟨690, by decide⟩, ⟨702, by decide⟩}
  have hseparate :
      ¬(booleanCrossSEFirst.rotationPermutation
        booleanCrossSEFirst_isPlane.1).SameCycle
          (⟨689, by decide⟩ : Fin booleanCrossSEFirst.dartCount)
          (⟨345, by decide⟩ : Fin booleanCrossSEFirst.dartCount) := by
    apply booleanCrossSEFirst.not_sameVertex_of_closedFinset
      booleanCrossSEFirst_isPlane.1 _ _ darts
    · decide
    · intro dart hdart
      simp only [darts, Finset.mem_insert, Finset.mem_singleton] at hdart
      rcases hdart with h | h | h
      all_goals subst dart; decide
    · decide
  exact hseparate hsame.symm

theorem booleanCrossSESecond_isPlane : booleanCrossSESecond.IsPlane := by
  apply booleanCrossSEFirst.joinVertexCorners_isPlane
    booleanCrossSEFirst_isPlane ⟨345, by decide⟩ ⟨689, by decide⟩
  · exact booleanCrossSESecond_sites_separate
  · apply booleanCrossSEFirst.sameFace_of_facePath
      booleanCrossSEFirst_isPlane.1 40 booleanCrossSEFirstPath
        booleanCrossSEFirstPath_step
    · rfl
    · rfl

def booleanCrossSEThird : MapCode :=
  booleanCrossSESecond.joinVertexCorners
    ⟨582, by decide⟩ ⟨687, by decide⟩

private def booleanCrossSESecondPath : Fin 35 → Fin 708 := ![
  531, 528, 535, 477, 474, 493, 496, 588, 579, 6,
  120, 127, 75, 72, 79, 21, 18, 37, 649, 626,
  628, 173, 170, 189, 656, 658, 660, 325, 322, 341,
  705, 682, 684, 686, 688]

private theorem booleanCrossSESecondPath_step (index : Fin 34) :
    booleanCrossSESecond.faceRotation
      (booleanCrossSESecondPath index.castSucc) =
        booleanCrossSESecondPath index.succ := by
  fin_cases index <;> rfl

theorem booleanCrossSEThird_sites_separate :
    ¬(booleanCrossSESecond.rotationPermutation
      booleanCrossSESecond_isPlane.1).SameCycle
        (⟨582, by decide⟩ : Fin booleanCrossSESecond.dartCount)
        (⟨687, by decide⟩ : Fin booleanCrossSESecond.dartCount) := by
  intro hsame
  let darts : Finset (Fin booleanCrossSESecond.dartCount) :=
      {⟨687, by decide⟩, ⟨688, by decide⟩, ⟨700, by decide⟩}
  have hseparate :
      ¬(booleanCrossSESecond.rotationPermutation
        booleanCrossSESecond_isPlane.1).SameCycle
          (⟨687, by decide⟩ : Fin booleanCrossSESecond.dartCount)
          (⟨582, by decide⟩ : Fin booleanCrossSESecond.dartCount) := by
    apply booleanCrossSESecond.not_sameVertex_of_closedFinset
      booleanCrossSESecond_isPlane.1 _ _ darts
    · decide
    · intro dart hdart
      simp only [darts, Finset.mem_insert, Finset.mem_singleton] at hdart
      rcases hdart with h | h | h
      all_goals subst dart; decide
    · decide
  exact hseparate hsame.symm

theorem booleanCrossSEThird_isPlane : booleanCrossSEThird.IsPlane := by
  apply booleanCrossSESecond.joinVertexCorners_isPlane
    booleanCrossSESecond_isPlane ⟨582, by decide⟩ ⟨687, by decide⟩
  · exact booleanCrossSEThird_sites_separate
  · apply booleanCrossSESecond.sameFace_of_facePath
      booleanCrossSESecond_isPlane.1 34 booleanCrossSESecondPath
        booleanCrossSESecondPath_step
    · rfl
    · rfl

def booleanCrossSECode : MapCode :=
  booleanCrossSEThird.joinVertexCorners
    ⟨534, by decide⟩ ⟨685, by decide⟩

private def booleanCrossSEThirdPath : Fin 31 → Fin 708 := ![
  477, 474, 493, 496, 588, 579, 6, 120, 127, 75,
  72, 79, 21, 18, 37, 649, 626, 628, 173, 170,
  189, 656, 658, 660, 325, 322, 341, 705, 682, 684, 686]

private theorem booleanCrossSEThirdPath_step (index : Fin 30) :
    booleanCrossSEThird.faceRotation
      (booleanCrossSEThirdPath index.castSucc) =
        booleanCrossSEThirdPath index.succ := by
  fin_cases index <;> rfl

theorem booleanCrossSECode_sites_separate :
    ¬(booleanCrossSEThird.rotationPermutation
      booleanCrossSEThird_isPlane.1).SameCycle
        (⟨534, by decide⟩ : Fin booleanCrossSEThird.dartCount)
        (⟨685, by decide⟩ : Fin booleanCrossSEThird.dartCount) := by
  intro hsame
  let darts : Finset (Fin booleanCrossSEThird.dartCount) :=
      {⟨685, by decide⟩, ⟨686, by decide⟩, ⟨698, by decide⟩}
  have hseparate :
      ¬(booleanCrossSEThird.rotationPermutation
        booleanCrossSEThird_isPlane.1).SameCycle
          (⟨685, by decide⟩ : Fin booleanCrossSEThird.dartCount)
          (⟨534, by decide⟩ : Fin booleanCrossSEThird.dartCount) := by
    apply booleanCrossSEThird.not_sameVertex_of_closedFinset
      booleanCrossSEThird_isPlane.1 _ _ darts
    · decide
    · intro dart hdart
      simp only [darts, Finset.mem_insert, Finset.mem_singleton] at hdart
      rcases hdart with h | h | h
      all_goals subst dart; decide
    · decide
  exact hseparate hsame.symm

theorem booleanCrossSECode_isPlane : booleanCrossSECode.IsPlane := by
  apply booleanCrossSEThird.joinVertexCorners_isPlane
    booleanCrossSEThird_isPlane ⟨534, by decide⟩ ⟨685, by decide⟩
  · exact booleanCrossSECode_sites_separate
  · apply booleanCrossSEThird.sameFace_of_facePath
      booleanCrossSEThird_isPlane.1 30 booleanCrossSEThirdPath
        booleanCrossSEThirdPath_step
    · rfl
    · rfl

theorem booleanCrossSECode_dartCount :
    booleanCrossSECode.dartCount = 708 := by rfl

def booleanCrossSEOuterFaceWalk : Fin 30 → Fin 708 := ![
  18, 37, 649, 626, 628, 173, 170, 189, 656, 658,
  660, 325, 322, 341, 705, 682, 684, 477, 474, 493,
  496, 588, 579, 6, 120, 127, 75, 72, 79, 21]

theorem booleanCrossSEOuterFaceWalk_injective :
    Function.Injective booleanCrossSEOuterFaceWalk := by decide

theorem booleanCrossSEOuterFaceWalk_step (index : Fin 30) :
    booleanCrossSECode.faceRotation
      (booleanCrossSEOuterFaceWalk index) =
        booleanCrossSEOuterFaceWalk (index + 1) := by
  fin_cases index <;> rfl

end Undec.Core.Holant.Problem
