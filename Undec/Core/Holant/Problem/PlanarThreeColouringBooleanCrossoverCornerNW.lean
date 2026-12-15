module

public import Undec.Core.Holant.Problem.PlanarThreeColouringBooleanCrossoverFiveComponentMap
public import Undec.Core.Holant.Problem.PlanarThreeColouringBooleanCrossoverCornerCell
public import Undec.Core.Holant.Source.MapVertexCycleClosedSet
public import Undec.Core.Holant.Source.MapFaceCycleIterate

/-!
# First physical corner of the Boolean crossing

The northwest wheel triangle joins the west and north converter frame
vertices. Its two unused rim vertices provide a new ordered gray/black
pair on the resulting outer face.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

def booleanCrossNWFirst : MapCode :=
  (booleanCrossFiveComponentCode.disjointSum booleanCrossCornerCode).joinVertexCorners
      (finSumFinEquiv (Sum.inl (36 : Fin 624)))
      (finSumFinEquiv (Sum.inr (26 : Fin 28)))

theorem booleanCrossNWFirst_isPlane : booleanCrossNWFirst.IsPlane := by
  exact booleanCrossFiveComponentCode.disjointSum_joinVertexCorners_isPlane
    booleanCrossCornerCode booleanCrossFiveComponentCode_isPlane
      booleanCrossCornerCode_isPlane
        (36 : Fin 624) (26 : Fin 28)

def booleanCrossNWSecond : MapCode :=
  booleanCrossNWFirst.joinVertexCorners
    ⟨41, by decide⟩ ⟨633, by decide⟩

theorem booleanCrossNWSecond_sites_separate :
    ¬(booleanCrossNWFirst.rotationPermutation
      booleanCrossNWFirst_isPlane.1).SameCycle
        (⟨41, by decide⟩ : Fin booleanCrossNWFirst.dartCount)
        (⟨633, by decide⟩ : Fin booleanCrossNWFirst.dartCount) := by
  apply booleanCrossNWFirst.not_sameVertex_of_closedFinset
      booleanCrossNWFirst_isPlane.1 _ _
        ({⟨41, by decide⟩, ⟨132, by decide⟩, ⟨134, by decide⟩,
          ⟨130, by decide⟩, ⟨57, by decide⟩, ⟨63, by decide⟩} :
          Finset (Fin booleanCrossNWFirst.dartCount))
  · decide
  · intro dart hdart
    simp only [Finset.mem_insert, Finset.mem_singleton] at hdart
    rcases hdart with h | h | h | h | h | h
    all_goals subst dart; decide
  · decide

theorem booleanCrossNWSecond_isPlane : booleanCrossNWSecond.IsPlane := by
  apply booleanCrossNWFirst.joinVertexCorners_isPlane
    booleanCrossNWFirst_isPlane ⟨41, by decide⟩ ⟨633, by decide⟩
  · exact booleanCrossNWSecond_sites_separate
  · apply booleanCrossNWFirst.sameFace_of_faceRotation_iterate
      booleanCrossNWFirst_isPlane.1 52
    rfl

def booleanCrossNWThird : MapCode :=
  booleanCrossNWSecond.joinVertexCorners
    ⟨278, by decide⟩ ⟨631, by decide⟩

theorem booleanCrossNWThird_sites_separate :
    ¬(booleanCrossNWSecond.rotationPermutation
      booleanCrossNWSecond_isPlane.1).SameCycle
        (⟨278, by decide⟩ : Fin booleanCrossNWSecond.dartCount)
        (⟨631, by decide⟩ : Fin booleanCrossNWSecond.dartCount) := by
  intro hsame
  let darts : Finset (Fin booleanCrossNWSecond.dartCount) :=
      {⟨631, by decide⟩, ⟨632, by decide⟩, ⟨644, by decide⟩}
  have hseparate :
      ¬(booleanCrossNWSecond.rotationPermutation
        booleanCrossNWSecond_isPlane.1).SameCycle
          (⟨631, by decide⟩ : Fin booleanCrossNWSecond.dartCount)
          (⟨278, by decide⟩ : Fin booleanCrossNWSecond.dartCount) := by
    apply booleanCrossNWSecond.not_sameVertex_of_closedFinset
      booleanCrossNWSecond_isPlane.1 _ _ darts
    · decide
    · intro dart hdart
      simp only [darts, Finset.mem_insert, Finset.mem_singleton] at hdart
      rcases hdart with h | h | h
      all_goals subst dart; decide
    · decide
  exact hseparate hsame.symm

theorem booleanCrossNWThird_isPlane : booleanCrossNWThird.IsPlane := by
  apply booleanCrossNWSecond.joinVertexCorners_isPlane
    booleanCrossNWSecond_isPlane ⟨278, by decide⟩ ⟨631, by decide⟩
  · exact booleanCrossNWThird_sites_separate
  · apply booleanCrossNWSecond.sameFace_of_faceRotation_iterate
      booleanCrossNWSecond_isPlane.1 46
    rfl

def booleanCrossNWCode : MapCode :=
  booleanCrossNWThird.joinVertexCorners
    ⟨230, by decide⟩ ⟨629, by decide⟩

theorem booleanCrossNWCode_sites_separate :
    ¬(booleanCrossNWThird.rotationPermutation
      booleanCrossNWThird_isPlane.1).SameCycle
        (⟨230, by decide⟩ : Fin booleanCrossNWThird.dartCount)
        (⟨629, by decide⟩ : Fin booleanCrossNWThird.dartCount) := by
  intro hsame
  let darts : Finset (Fin booleanCrossNWThird.dartCount) :=
      {⟨629, by decide⟩, ⟨630, by decide⟩, ⟨642, by decide⟩}
  have hseparate :
      ¬(booleanCrossNWThird.rotationPermutation
        booleanCrossNWThird_isPlane.1).SameCycle
          (⟨629, by decide⟩ : Fin booleanCrossNWThird.dartCount)
          (⟨230, by decide⟩ : Fin booleanCrossNWThird.dartCount) := by
    apply booleanCrossNWThird.not_sameVertex_of_closedFinset
      booleanCrossNWThird_isPlane.1 _ _ darts
    · decide
    · intro dart hdart
      simp only [darts, Finset.mem_insert, Finset.mem_singleton] at hdart
      rcases hdart with h | h | h
      all_goals subst dart; decide
    · decide
  exact hseparate hsame.symm

theorem booleanCrossNWCode_isPlane : booleanCrossNWCode.IsPlane := by
  apply booleanCrossNWThird.joinVertexCorners_isPlane
    booleanCrossNWThird_isPlane ⟨230, by decide⟩ ⟨629, by decide⟩
  · exact booleanCrossNWCode_sites_separate
  · apply booleanCrossNWThird.sameFace_of_faceRotation_iterate
      booleanCrossNWThird_isPlane.1 42
    rfl

theorem booleanCrossNWCode_dartCount :
    booleanCrossNWCode.dartCount = 652 := by rfl

def booleanCrossNWOuterFaceWalk : Fin 42 → Fin 652 := ![
  18, 37, 649, 626, 628, 173, 170, 189, 192, 284, 275,
  2, 424, 431, 379, 376, 383, 325, 322, 341, 344, 436,
  427, 4, 576, 583, 531, 528, 535, 477, 474, 493, 496,
  588, 579, 6, 120, 127, 75, 72, 79, 21]

theorem booleanCrossNWOuterFaceWalk_injective :
    Function.Injective booleanCrossNWOuterFaceWalk := by decide

theorem booleanCrossNWOuterFaceWalk_step (index : Fin 42) :
    booleanCrossNWCode.faceRotation
      (booleanCrossNWOuterFaceWalk index) =
        booleanCrossNWOuterFaceWalk (index + 1) := by
  fin_cases index <;> rfl

end Undec.Core.Holant.Problem
