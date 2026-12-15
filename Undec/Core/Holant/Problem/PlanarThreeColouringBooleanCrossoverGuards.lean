module

public import Undec.Core.Holant.Problem.PlanarThreeColouringBooleanCrossoverCornerSW
public import Undec.Core.Holant.Problem.PlanarPottsTwoCornerEdgeInput
public import Undec.Core.Holant.Problem.PlanarPottsTwoCornerEdgeSafeFaceWalk
public import Undec.Core.Holant.Source.MapFacePathCertificate

/-!
# The two physical white guards of the Boolean crossing

The horizontal inside values touch two distinct six-dart faces with
white vertices of the northeast and southwest corner cells. Adding
one edge in each face excludes the white value on both halves of the
horizontal crossing. The edges leave the four-port exterior untouched.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

def booleanCrossWestGuardFaceWalk : Fin 6 → Fin 736 := ![
  120, 127, 733, 588, 579, 6]

theorem booleanCrossWestGuardFaceWalk_injective :
    Function.Injective booleanCrossWestGuardFaceWalk := by decide

theorem booleanCrossWestGuardFaceWalk_step (index : Fin 6) :
    booleanCrossFourCornerCode.faceRotation
      (booleanCrossWestGuardFaceWalk index) =
        booleanCrossWestGuardFaceWalk (index + 1) := by
  fin_cases index <;> rfl

def booleanCrossEastGuardFaceWalk : Fin 6 → Fin 736 := ![
  424, 431, 677, 284, 275, 2]

theorem booleanCrossEastGuardFaceWalk_injective :
    Function.Injective booleanCrossEastGuardFaceWalk := by decide

theorem booleanCrossEastGuardFaceWalk_step (index : Fin 6) :
    booleanCrossFourCornerCode.faceRotation
      (booleanCrossEastGuardFaceWalk index) =
        booleanCrossEastGuardFaceWalk (index + 1) := by
  fin_cases index <;> rfl

/-- The west horizontal centre can reach the southwest white corner
through a single face. -/
theorem booleanCrossWestGuard_sameFace :
    (booleanCrossFourCornerCode.facePermutation
      booleanCrossFourCornerCode_isPlane.1).SameCycle
        (booleanCrossFourCornerCode.rotation
          (⟨7, by decide⟩ : Fin booleanCrossFourCornerCode.dartCount))
        (booleanCrossFourCornerCode.rotation
          (⟨126, by decide⟩ : Fin booleanCrossFourCornerCode.dartCount)) := by
  have hstart : booleanCrossFourCornerCode.rotation
      (⟨7, by decide⟩ : Fin booleanCrossFourCornerCode.dartCount) =
        (⟨120, by decide⟩ : Fin booleanCrossFourCornerCode.dartCount) := by rfl
  have hfinish : booleanCrossFourCornerCode.rotation
      (⟨126, by decide⟩ : Fin booleanCrossFourCornerCode.dartCount) =
        (⟨733, by decide⟩ : Fin booleanCrossFourCornerCode.dartCount) := by rfl
  have hstep0 : booleanCrossFourCornerCode.faceRotation
      (⟨120, by decide⟩ : Fin booleanCrossFourCornerCode.dartCount) =
        (⟨127, by decide⟩ : Fin booleanCrossFourCornerCode.dartCount) := by
    exact booleanCrossWestGuardFaceWalk_step (0 : Fin 6)
  have hstep1 : booleanCrossFourCornerCode.faceRotation
      (⟨127, by decide⟩ : Fin booleanCrossFourCornerCode.dartCount) =
        (⟨733, by decide⟩ : Fin booleanCrossFourCornerCode.dartCount) := by
    exact booleanCrossWestGuardFaceWalk_step (1 : Fin 6)
  apply booleanCrossFourCornerCode.sameFace_of_faceRotation_iterate
    booleanCrossFourCornerCode_isPlane.1 2
  change booleanCrossFourCornerCode.faceRotation
    (booleanCrossFourCornerCode.faceRotation
      (booleanCrossFourCornerCode.rotation ⟨7, by decide⟩)) =
      booleanCrossFourCornerCode.rotation ⟨126, by decide⟩
  rw [hstart, hstep0, hstep1, hfinish]

theorem booleanCrossWestGuard_distinct :
    (⟨7, by decide⟩ : Fin booleanCrossFourCornerCode.dartCount) ≠
      ⟨126, by decide⟩ := by decide

def booleanCrossWestGuardInput : PlanarPottsInput :=
  twoCornerPlanarPottsInput
    ⟨booleanCrossFourCornerCode, booleanCrossFourCornerCode_isPlane⟩
      ⟨7, by decide⟩ ⟨126, by decide⟩
        booleanCrossWestGuard_distinct
        booleanCrossWestGuard_sameFace

def booleanCrossWestGuardCode : MapCode :=
  twoCornerEdgeMapCode booleanCrossFourCornerCode
    ⟨7, by decide⟩ ⟨126, by decide⟩

theorem booleanCrossWestGuardCode_isPlane :
    booleanCrossWestGuardCode.IsPlane :=
  booleanCrossWestGuardInput.property

theorem booleanCrossWestGuardCode_dartCount :
    booleanCrossWestGuardCode.dartCount = 738 := by rfl

/-- The east centre and northeast white corner retain their six-dart
face after inserting the west guard edge. -/
def booleanCrossEastGuardAfterWestFaceWalk : Fin 6 → Fin 738 := ![
  424, 431, 677, 284, 275, 2]

theorem booleanCrossEastGuardAfterWestFaceWalk_step (index : Fin 6) :
    booleanCrossWestGuardCode.faceRotation
      (booleanCrossEastGuardAfterWestFaceWalk index) =
        booleanCrossEastGuardAfterWestFaceWalk (index + 1) := by
  fin_cases index <;> rfl

theorem booleanCrossEastGuard_sameFace_afterWest :
    (booleanCrossWestGuardCode.facePermutation
      booleanCrossWestGuardCode_isPlane.1).SameCycle
        (booleanCrossWestGuardCode.rotation
          (⟨3, by decide⟩ : Fin booleanCrossWestGuardCode.dartCount))
        (booleanCrossWestGuardCode.rotation
          (⟨430, by decide⟩ : Fin booleanCrossWestGuardCode.dartCount)) := by
  have hstart : booleanCrossWestGuardCode.rotation
      (⟨3, by decide⟩ : Fin booleanCrossWestGuardCode.dartCount) =
        (⟨424, by decide⟩ : Fin booleanCrossWestGuardCode.dartCount) := by rfl
  have hfinish : booleanCrossWestGuardCode.rotation
      (⟨430, by decide⟩ : Fin booleanCrossWestGuardCode.dartCount) =
        (⟨677, by decide⟩ : Fin booleanCrossWestGuardCode.dartCount) := by rfl
  have hstep0 : booleanCrossWestGuardCode.faceRotation
      (⟨424, by decide⟩ : Fin booleanCrossWestGuardCode.dartCount) =
        (⟨431, by decide⟩ : Fin booleanCrossWestGuardCode.dartCount) := by
    exact booleanCrossEastGuardAfterWestFaceWalk_step (0 : Fin 6)
  have hstep1 : booleanCrossWestGuardCode.faceRotation
      (⟨431, by decide⟩ : Fin booleanCrossWestGuardCode.dartCount) =
        (⟨677, by decide⟩ : Fin booleanCrossWestGuardCode.dartCount) := by
    exact booleanCrossEastGuardAfterWestFaceWalk_step (1 : Fin 6)
  apply booleanCrossWestGuardCode.sameFace_of_faceRotation_iterate
    booleanCrossWestGuardCode_isPlane.1 2
  change booleanCrossWestGuardCode.faceRotation
    (booleanCrossWestGuardCode.faceRotation
      (booleanCrossWestGuardCode.rotation ⟨3, by decide⟩)) =
      booleanCrossWestGuardCode.rotation ⟨430, by decide⟩
  rw [hstart, hstep0, hstep1, hfinish]

theorem booleanCrossEastGuard_distinct :
    (⟨3, by decide⟩ : Fin booleanCrossWestGuardCode.dartCount) ≠
      ⟨430, by decide⟩ := by decide

def booleanCrossGuardedInput : PlanarPottsInput :=
  twoCornerPlanarPottsInput
    ⟨booleanCrossWestGuardCode, booleanCrossWestGuardCode_isPlane⟩
      ⟨3, by decide⟩ ⟨430, by decide⟩
        booleanCrossEastGuard_distinct
        booleanCrossEastGuard_sameFace_afterWest

def booleanCrossGuardedCode : MapCode :=
  twoCornerEdgeMapCode booleanCrossWestGuardCode
    ⟨3, by decide⟩ ⟨430, by decide⟩

theorem booleanCrossGuardedCode_isPlane :
    booleanCrossGuardedCode.IsPlane :=
  booleanCrossGuardedInput.property

theorem booleanCrossGuardedCode_dartCount :
    booleanCrossGuardedCode.dartCount = 740 := by rfl

theorem booleanCrossGuardedInput_code :
    booleanCrossGuardedInput.val = booleanCrossGuardedCode := rfl

/-- Neither internal guard insertion changes the exterior 24-cycle.
The inclusions are numeric casts, so the displayed darts keep their
original numbers. -/
def booleanCrossGuardedOuterFaceWalk (index : Fin 24) : Fin 740 :=
  pendantOldDart booleanCrossWestGuardCode
    (pendantOldDart booleanCrossFourCornerCode
      (booleanCrossFourCornerOuterFaceWalk index))

theorem booleanCrossGuardedOuterFaceWalk_injective :
    Function.Injective booleanCrossGuardedOuterFaceWalk := by
  intro first second heq
  apply booleanCrossFourCornerOuterFaceWalk_injective
  apply Fin.ext
  have hval := congrArg Fin.val heq
  change (booleanCrossFourCornerOuterFaceWalk first).val =
    (booleanCrossFourCornerOuterFaceWalk second).val at hval
  exact hval

private theorem westOuterTargets :
    booleanCrossFourCornerCode.rotation
      (⟨7, by decide⟩ : Fin booleanCrossFourCornerCode.dartCount) =
      (⟨120, by decide⟩ : Fin booleanCrossFourCornerCode.dartCount) ∧
    booleanCrossFourCornerCode.rotation
      (⟨126, by decide⟩ : Fin booleanCrossFourCornerCode.dartCount) =
      (⟨733, by decide⟩ : Fin booleanCrossFourCornerCode.dartCount) :=
  ⟨rfl, rfl⟩

private theorem westOuterAvoids (index : Fin 24) :
    booleanCrossFourCornerCode.faceRotation
        (booleanCrossFourCornerOuterFaceWalk index) ≠
          booleanCrossFourCornerCode.rotation (⟨7, by decide⟩ : Fin 736) ∧
    booleanCrossFourCornerCode.faceRotation
        (booleanCrossFourCornerOuterFaceWalk index) ≠
          booleanCrossFourCornerCode.rotation (⟨126, by decide⟩ : Fin 736) := by
  rw [booleanCrossFourCornerOuterFaceWalk_step index]
  change booleanCrossFourCornerOuterFaceWalk (index + 1) ≠
      (⟨120, by decide⟩ : Fin 736) ∧
    booleanCrossFourCornerOuterFaceWalk (index + 1) ≠
      (⟨733, by decide⟩ : Fin 736)
  fin_cases index <;> decide

private theorem westOuterStep (index : Fin 24) :
    booleanCrossWestGuardCode.faceRotation
      (pendantOldDart booleanCrossFourCornerCode
        (booleanCrossFourCornerOuterFaceWalk index)) =
      pendantOldDart booleanCrossFourCornerCode
        (booleanCrossFourCornerOuterFaceWalk (index + 1)) := by
  exact twoCornerEdge_faceRotation_old_of_avoids
    booleanCrossFourCornerCode booleanCrossFourCornerCode_isPlane.1
    (⟨7, by decide⟩ : Fin 736) (⟨126, by decide⟩ : Fin 736)
    (booleanCrossFourCornerOuterFaceWalk index)
    (westOuterAvoids index).1 (westOuterAvoids index).2 |>.trans
      (congrArg (pendantOldDart booleanCrossFourCornerCode)
        (booleanCrossFourCornerOuterFaceWalk_step index))

private theorem eastOuterTargets :
    booleanCrossWestGuardCode.rotation
      (⟨3, by decide⟩ : Fin booleanCrossWestGuardCode.dartCount) =
      (⟨424, by decide⟩ : Fin booleanCrossWestGuardCode.dartCount) ∧
    booleanCrossWestGuardCode.rotation
      (⟨430, by decide⟩ : Fin booleanCrossWestGuardCode.dartCount) =
      (⟨677, by decide⟩ : Fin booleanCrossWestGuardCode.dartCount) :=
  ⟨rfl, rfl⟩

private theorem eastOuterAvoids (index : Fin 24) :
    booleanCrossWestGuardCode.faceRotation
      (pendantOldDart booleanCrossFourCornerCode
        (booleanCrossFourCornerOuterFaceWalk index)) ≠
          booleanCrossWestGuardCode.rotation (⟨3, by decide⟩ : Fin 738) ∧
    booleanCrossWestGuardCode.faceRotation
      (pendantOldDart booleanCrossFourCornerCode
        (booleanCrossFourCornerOuterFaceWalk index)) ≠
          booleanCrossWestGuardCode.rotation (⟨430, by decide⟩ : Fin 738) := by
  rw [westOuterStep index]
  change (Fin.castAdd 2
      (booleanCrossFourCornerOuterFaceWalk (index + 1)) : Fin 738) ≠
        (⟨424, by decide⟩ : Fin 738) ∧
    (Fin.castAdd 2
      (booleanCrossFourCornerOuterFaceWalk (index + 1)) : Fin 738) ≠
        (⟨677, by decide⟩ : Fin 738)
  fin_cases index <;> decide

theorem booleanCrossGuardedOuterFaceWalk_step (index : Fin 24) :
    booleanCrossGuardedCode.faceRotation
      (booleanCrossGuardedOuterFaceWalk index) =
        booleanCrossGuardedOuterFaceWalk (index + 1) := by
  have hstep := twoCornerEdge_faceRotation_old_of_avoids
    booleanCrossWestGuardCode booleanCrossWestGuardCode_isPlane.1
    (⟨3, by decide⟩ : Fin 738) (⟨430, by decide⟩ : Fin 738)
    (pendantOldDart booleanCrossFourCornerCode
      (booleanCrossFourCornerOuterFaceWalk index))
    (eastOuterAvoids index).1 (eastOuterAvoids index).2
  change booleanCrossGuardedCode.faceRotation
      (pendantOldDart booleanCrossWestGuardCode
        (pendantOldDart booleanCrossFourCornerCode
          (booleanCrossFourCornerOuterFaceWalk index))) =
    pendantOldDart booleanCrossWestGuardCode
      (pendantOldDart booleanCrossFourCornerCode
        (booleanCrossFourCornerOuterFaceWalk (index + 1)))
  exact hstep.trans (congrArg
    (pendantOldDart booleanCrossWestGuardCode)
    (westOuterStep index))

def booleanCrossGuardedSignalPort : Fin 4 → Fin 740 := ![
  18, 170, 322, 474]

def booleanCrossGuardedSignalPosition : Fin 4 → Fin 24 := ![
  0, 6, 12, 18]

theorem booleanCrossGuardedSignalPosition_strictMono :
    StrictMono booleanCrossGuardedSignalPosition := by decide

theorem booleanCrossGuardedSignalPort_at (port : Fin 4) :
    booleanCrossGuardedSignalPort port =
      booleanCrossGuardedOuterFaceWalk
        (booleanCrossGuardedSignalPosition port) := by
  fin_cases port <;> rfl

end Undec.Core.Holant.Problem
