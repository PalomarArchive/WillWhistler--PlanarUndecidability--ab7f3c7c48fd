module

public import Undec.Core.Holant.Problem.PlanarThreeColouringHuntMarkedCell
public import Undec.Core.Holant.Problem.PlanarPottsDisjointSumJoin

/-!
# Literal two-cell Hunt boundary with optional marks

Each cell is the 64-dart weak crossover or the 66-dart marked cell.
The first cell's east port joins the second cell's west port in the
horizontal case; its south port joins the second cell's north port in
the vertical case. The displayed face walks certify all eight choices
of orientation and two Boolean marks on the actual joined map.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

/-- `false` is the 64-dart unmarked cell; `true` is the 66-dart cell. -/
def huntOptionalMarkedCellInput (marked : Bool) : PlanarPottsInput :=
  if marked then huntMarkedCellInput else huntWeakCrossoverInput

/-- The physical exterior W,N,E,S port of either cell. -/
def huntOptionalMarkedCellPort (marked : Bool) (side : Fin 4) :
    Fin (huntOptionalMarkedCellInput marked).val.dartCount := by
  cases marked with
  | false => exact huntWeakCrossoverPort side
  | true => exact huntMarkedCellPort side

/-- The old rotation predecessor of the physical port. -/
def huntOptionalMarkedCellPortCorner (marked : Bool) (side : Fin 4) :
    Fin (huntOptionalMarkedCellInput marked).val.dartCount := by
  cases marked with
  | false => exact huntUnmarkedCellPortCorner side
  | true => exact huntMarkedCellPortCorner side

theorem huntOptionalMarkedCellPortCorner_target
    (marked : Bool) (side : Fin 4) :
    (huntOptionalMarkedCellInput marked).val.rotation
      (huntOptionalMarkedCellPortCorner marked side) =
        huntOptionalMarkedCellPort marked side := by
  cases marked with
  | false => exact huntUnmarkedCellPortCorner_target side
  | true => exact huntMarkedCellPortCorner_target side

/-- `vertical = false` joins E to W; `vertical = true` joins S to N. -/
def huntOptionalMarkedTwoCellInput
    (vertical firstMarked secondMarked : Bool) : PlanarPottsInput :=
  joinDisjointPlanarPottsInput
    (huntOptionalMarkedCellInput firstMarked)
    (huntOptionalMarkedCellInput secondMarked)
    (huntOptionalMarkedCellPortCorner firstMarked
      (if vertical then 3 else 2))
    (huntOptionalMarkedCellPortCorner secondMarked
      (if vertical then 1 else 0))

def huntOptionalMarkedTwoCellCode
    (vertical firstMarked secondMarked : Bool) : MapCode :=
  (huntOptionalMarkedTwoCellInput vertical firstMarked secondMarked).val

theorem huntOptionalMarkedTwoCellCode_isPlane
    (vertical firstMarked secondMarked : Bool) :
    (huntOptionalMarkedTwoCellCode vertical firstMarked secondMarked).IsPlane :=
  (huntOptionalMarkedTwoCellInput vertical firstMarked secondMarked).property

theorem huntOptionalMarkedTwoCellCode_dartCount
    (vertical firstMarked secondMarked : Bool) :
    (huntOptionalMarkedTwoCellCode vertical firstMarked secondMarked).dartCount =
      128 + 2 * firstMarked.toNat + 2 * secondMarked.toNat := by
  cases vertical <;> cases firstMarked <;> cases secondMarked <;> rfl

/-- The exterior face has eight positions per unmarked cell and seven
per marked cell. One join concatenates the two exterior faces. -/
def huntOptionalMarkedTwoCellOuterLength
    (firstMarked secondMarked : Bool) : ℕ :=
  if firstMarked then (if secondMarked then 14 else 15)
  else (if secondMarked then 15 else 16)

instance huntOptionalMarkedTwoCellOuterLength_neZero
    (firstMarked secondMarked : Bool) :
    NeZero (huntOptionalMarkedTwoCellOuterLength firstMarked secondMarked) :=
  ⟨by cases firstMarked <;> cases secondMarked <;> decide⟩

/-- A complete literal exterior face walk. The first dart is always
the first cell's west terminal. -/
def huntOptionalMarkedTwoCellOuterFaceWalk
    (vertical firstMarked secondMarked : Bool) :
    Fin (huntOptionalMarkedTwoCellOuterLength firstMarked secondMarked) →
      Fin (huntOptionalMarkedTwoCellCode vertical firstMarked secondMarked).dartCount := by
  cases firstMarked with
  | false =>
    cases secondMarked with
    | false =>
      cases vertical with
      | false =>
        change Fin 16 → Fin 128
        exact ![0,7,10,21,64,71,74,85,82,91,86,69,18,27,22,5]
      | true =>
        change Fin 16 → Fin 128
        exact ![0,7,10,21,18,27,74,85,82,91,86,69,64,71,22,5]
    | true =>
      cases vertical with
      | false =>
        change Fin 15 → Fin 130
        exact ![0,7,10,21,128,74,85,82,91,86,69,18,27,22,5]
      | true =>
        change Fin 15 → Fin 130
        exact ![0,7,10,21,18,27,74,85,82,91,86,69,128,22,5]
  | true =>
    cases secondMarked with
    | false =>
      cases vertical with
      | false =>
        change Fin 15 → Fin 130
        exact ![64,10,21,66,73,76,87,84,93,88,71,18,27,22,5]
      | true =>
        change Fin 15 → Fin 130
        exact ![64,10,21,18,27,76,87,84,93,88,71,66,73,22,5]
    | true =>
      cases vertical with
      | false =>
        change Fin 14 → Fin 132
        exact ![64,10,21,130,76,87,84,93,88,71,18,27,22,5]
      | true =>
        change Fin 14 → Fin 132
        exact ![64,10,21,18,27,76,87,84,93,88,71,130,22,5]

theorem huntOptionalMarkedTwoCellOuterFaceWalk_injective
    (vertical firstMarked secondMarked : Bool) :
    Function.Injective
      (huntOptionalMarkedTwoCellOuterFaceWalk vertical firstMarked secondMarked) := by
  cases vertical <;> cases firstMarked <;> cases secondMarked <;> decide

theorem huntOptionalMarkedTwoCellOuterFaceWalk_step
    (vertical firstMarked secondMarked : Bool)
    (index : Fin (huntOptionalMarkedTwoCellOuterLength firstMarked secondMarked)) :
    (huntOptionalMarkedTwoCellCode vertical firstMarked secondMarked).faceRotation
      (huntOptionalMarkedTwoCellOuterFaceWalk vertical firstMarked secondMarked index) =
        huntOptionalMarkedTwoCellOuterFaceWalk vertical firstMarked secondMarked
          (index + 1) := by
  letI : NeZero (huntOptionalMarkedTwoCellOuterLength
      firstMarked secondMarked) :=
    ⟨by cases firstMarked <;> cases secondMarked <;> decide⟩
  cases vertical <;> cases firstMarked <;> cases secondMarked <;>
    fin_cases index <;> decide

/-- The six terminal darts not identified by the first join, in the
cyclic order of the exterior face. -/
def huntOptionalMarkedTwoCellOpenPort
    (vertical firstMarked secondMarked : Bool) :
    Fin 6 → Fin (huntOptionalMarkedTwoCellCode vertical firstMarked secondMarked).dartCount :=
  if vertical then
    ![finSumFinEquiv (Sum.inl (huntOptionalMarkedCellPort firstMarked 0)),
      finSumFinEquiv (Sum.inl (huntOptionalMarkedCellPort firstMarked 1)),
      finSumFinEquiv (Sum.inl (huntOptionalMarkedCellPort firstMarked 2)),
      finSumFinEquiv (Sum.inr (huntOptionalMarkedCellPort secondMarked 2)),
      finSumFinEquiv (Sum.inr (huntOptionalMarkedCellPort secondMarked 3)),
      finSumFinEquiv (Sum.inr (huntOptionalMarkedCellPort secondMarked 0))]
  else
    ![finSumFinEquiv (Sum.inl (huntOptionalMarkedCellPort firstMarked 0)),
      finSumFinEquiv (Sum.inl (huntOptionalMarkedCellPort firstMarked 1)),
      finSumFinEquiv (Sum.inr (huntOptionalMarkedCellPort secondMarked 1)),
      finSumFinEquiv (Sum.inr (huntOptionalMarkedCellPort secondMarked 2)),
      finSumFinEquiv (Sum.inr (huntOptionalMarkedCellPort secondMarked 3)),
      finSumFinEquiv (Sum.inl (huntOptionalMarkedCellPort firstMarked 3))]

def huntOptionalMarkedTwoCellOpenPosition
    (vertical firstMarked secondMarked : Bool) :
    Fin 6 → Fin (huntOptionalMarkedTwoCellOuterLength firstMarked secondMarked) := by
  cases firstMarked with
  | false =>
    cases secondMarked with
    | false =>
      cases vertical with
      | false => exact ![0,2,6,8,10,14]
      | true => exact ![0,2,4,8,10,12]
    | true =>
      cases vertical with
      | false => exact ![0,2,5,7,9,13]
      | true => exact ![0,2,4,8,10,12]
  | true =>
    cases secondMarked with
    | false =>
      cases vertical with
      | false => exact ![0,1,5,7,9,13]
      | true => exact ![0,1,3,7,9,11]
    | true =>
      cases vertical with
      | false => exact ![0,1,4,6,8,12]
      | true => exact ![0,1,3,7,9,11]

theorem huntOptionalMarkedTwoCellOpenPosition_strictMono
    (vertical firstMarked secondMarked : Bool) :
    StrictMono (huntOptionalMarkedTwoCellOpenPosition
      vertical firstMarked secondMarked) := by
  cases vertical <;> cases firstMarked <;> cases secondMarked <;> decide

theorem huntOptionalMarkedTwoCellOpenPort_at
    (vertical firstMarked secondMarked : Bool) (index : Fin 6) :
    huntOptionalMarkedTwoCellOpenPort vertical firstMarked secondMarked index =
      huntOptionalMarkedTwoCellOuterFaceWalk vertical firstMarked secondMarked
        (huntOptionalMarkedTwoCellOpenPosition
          vertical firstMarked secondMarked index) := by
  cases vertical <;> cases firstMarked <;> cases secondMarked <;>
    fin_cases index <;> rfl

/-- The first vertex join imposes equality of the displayed physical
ports, not merely an equality of unspecified corner darts. -/
theorem huntOptionalMarkedTwoCell_colour_iff
    (vertical firstMarked secondMarked : Bool)
    (colour : Fin (huntOptionalMarkedTwoCellCode
      vertical firstMarked secondMarked).dartCount → Fin 3) :
    ProperThreeColouring
        (huntOptionalMarkedTwoCellCode vertical firstMarked secondMarked)
        colour ↔
      let parts := disjointSumColourEquiv
        (huntOptionalMarkedCellInput firstMarked).val
        (huntOptionalMarkedCellInput secondMarked).val (Fin 3) colour
      ProperThreeColouring
          (huntOptionalMarkedCellInput firstMarked).val parts.1 ∧
        ProperThreeColouring
          (huntOptionalMarkedCellInput secondMarked).val parts.2 ∧
          parts.1 (huntOptionalMarkedCellPort firstMarked
            (if vertical then 3 else 2)) =
            parts.2 (huntOptionalMarkedCellPort secondMarked
              (if vertical then 1 else 0)) := by
  simpa only [huntOptionalMarkedTwoCellCode,
    huntOptionalMarkedTwoCellInput,
    joinDisjointPlanarPottsInput,
    huntOptionalMarkedCellPortCorner_target] using
    (properThreeColouring_disjointSum_join_successor_iff
      (huntOptionalMarkedCellInput firstMarked).val
      (huntOptionalMarkedCellInput secondMarked).val
      (huntOptionalMarkedCellInput firstMarked).property.1
      (huntOptionalMarkedCellInput secondMarked).property.1
      (huntOptionalMarkedCellPortCorner firstMarked
        (if vertical then 3 else 2))
      (huntOptionalMarkedCellPortCorner secondMarked
        (if vertical then 1 else 0)) colour)

private theorem huntOptionalMarkedTwoCellOuterFaceWalk_iterate
    (vertical firstMarked secondMarked : Bool) (count : ℕ)
    (hcount : count < huntOptionalMarkedTwoCellOuterLength
      firstMarked secondMarked) :
    ((huntOptionalMarkedTwoCellCode vertical firstMarked secondMarked).faceRotation^[count])
      (huntOptionalMarkedTwoCellOuterFaceWalk
        vertical firstMarked secondMarked 0) =
      huntOptionalMarkedTwoCellOuterFaceWalk
        vertical firstMarked secondMarked ⟨count, hcount⟩ := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hindex :
        (⟨count, by omega⟩ : Fin
          (huntOptionalMarkedTwoCellOuterLength firstMarked secondMarked)) + 1 =
            ⟨count + 1, hcount⟩ := by
      apply Fin.ext
      simp [Fin.val_add, Nat.mod_eq_of_lt hcount]
    simpa only [hindex] using
      huntOptionalMarkedTwoCellOuterFaceWalk_step
        vertical firstMarked secondMarked ⟨count, by omega⟩

/-- All six remaining physical terminals lie on the single displayed
exterior face, for every mark combination and either join direction. -/
theorem huntOptionalMarkedTwoCellOpenPort_sameFace
    (vertical firstMarked secondMarked : Bool)
    (first second : Fin 6) :
    ((huntOptionalMarkedTwoCellCode vertical firstMarked secondMarked).facePermutation
      (huntOptionalMarkedTwoCellCode_isPlane
        vertical firstMarked secondMarked).1).SameCycle
      (huntOptionalMarkedTwoCellOpenPort
        vertical firstMarked secondMarked first)
      (huntOptionalMarkedTwoCellOpenPort
        vertical firstMarked secondMarked second) := by
  let code := huntOptionalMarkedTwoCellCode vertical firstMarked secondMarked
  let port := huntOptionalMarkedTwoCellOpenPort
    vertical firstMarked secondMarked
  have hfirst (index : Fin 6) :
      (code.facePermutation
        (huntOptionalMarkedTwoCellCode_isPlane
          vertical firstMarked secondMarked).1).SameCycle
        (port 0) (port index) := by
    apply code.sameFace_of_faceRotation_iterate
      (huntOptionalMarkedTwoCellCode_isPlane
        vertical firstMarked secondMarked).1
      (huntOptionalMarkedTwoCellOpenPosition
        vertical firstMarked secondMarked index).val
    have hzero :
        huntOptionalMarkedTwoCellOuterFaceWalk
          vertical firstMarked secondMarked 0 = port 0 := by
      cases vertical <;> cases firstMarked <;> cases secondMarked <;> rfl
    rw [← hzero,
      huntOptionalMarkedTwoCellOuterFaceWalk_iterate]
    simpa only [port] using
      (huntOptionalMarkedTwoCellOpenPort_at
        vertical firstMarked secondMarked index).symm
  exact (hfirst first).symm.trans (hfirst second)

end Undec.Core.Holant.Problem
