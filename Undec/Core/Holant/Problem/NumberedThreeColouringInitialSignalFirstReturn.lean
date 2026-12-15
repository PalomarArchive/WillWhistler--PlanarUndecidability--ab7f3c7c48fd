module

public import Undec.Core.Holant.Problem.NumberedThreeColouringCrossingBoundaryEmbedding
public import Undec.Core.Holant.Source.PermutationMarkedSegmentSwap

/-!
# Initial marked returns on the compact guarded-crossing boundary

The literal forest has one 24-point exterior face cycle per guarded
crossing. Its four signal targets occur at positions 0, 6, 12, 18.
This module gives the exact first-return permutation on those marked
positions, before any south or east corner joins.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinProgram

open Equiv Equiv.Perm
open Undec.Core.Holant.Source.Permutation
open NumberedThreeColouringPhysicalDisjointTablesProgram

def boundaryShift (count : ℕ) :
    Equiv.Perm (Fin count × Fin 24) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 1)

def signalCycle : Equiv.Perm (Fin 24) :=
  List.formPerm [(0 : Fin 24), 6, 12, 18]

def boundarySignalReturn (count : ℕ) :
    Equiv.Perm (Fin count × Fin 24) :=
  Equiv.prodCongr (Equiv.refl _) signalCycle

def signalMarked (count : ℕ) :
    Set (Fin count × Fin 24) :=
  {point | ∃ side : Fin 4,
    point.2 = crossingSignalPosition side}

theorem boundaryShift_pow
    (count steps : ℕ) (point : Fin count × Fin 24) :
    (boundaryShift count ^ steps) point =
      (point.1, point.2 + (Fin.ofNat 24 steps)) := by
  induction steps with
  | zero => simp [boundaryShift]
  | succ steps ih =>
      rw [pow_succ', mul_apply, ih]
      simp [boundaryShift, Fin.ofNat, Nat.add_mod, add_assoc]
      apply Fin.ext
      simp [Fin.val_add, Nat.add_mod]

private theorem signalCycle_apply
    (side : Fin 4) :
    signalCycle (crossingSignalPosition side) =
      crossingSignalPosition (side + 1) := by
  fin_cases side <;> decide

private theorem signalPosition_six_steps
    (side : Fin 4) :
    crossingSignalPosition side + (6 : Fin 24) =
      crossingSignalPosition (side + 1) := by
  fin_cases side <;> decide

private theorem signalPosition_interior_avoid
    (side other : Fin 4) (steps : ℕ)
    (hpositive : 0 < steps) (hshort : steps < 6) :
    crossingSignalPosition side + (Fin.ofNat 24 steps) ≠
      crossingSignalPosition other := by
  fin_cases side <;> fin_cases other <;>
    interval_cases steps <;> decide

/-- The initial compact boundary's exact first-return permutation
on the four signal positions of every crossing is W→N→E→S→W. -/
theorem initialBoundary_signalFirstReturn (count : ℕ) :
    FirstReturnOnMarked
      (boundaryShift count) (signalMarked count)
      (boundarySignalReturn count) := by
  intro point hpoint
  obtain ⟨side, hside⟩ := hpoint
  refine ⟨6, by decide, ?_, ?_⟩
  · rw [boundaryShift_pow]
    apply Prod.ext
    · rfl
    · change point.2 + (6 : Fin 24) = signalCycle point.2
      rw [hside, signalCycle_apply]
      exact signalPosition_six_steps side
  · intro steps hpositive hshort hmarked
    obtain ⟨other, hother⟩ := hmarked
    rw [boundaryShift_pow] at hother
    exact signalPosition_interior_avoid side other steps
      hpositive hshort (by simpa [hside] using hother)

theorem initialBoundary_signalClosed (count : ℕ) :
    ∀ point ∈ signalMarked count,
      boundarySignalReturn count point ∈ signalMarked count := by
  intro point hpoint
  obtain ⟨side, hside⟩ := hpoint
  refine ⟨side + 1, ?_⟩
  change signalCycle point.2 = crossingSignalPosition (side + 1)
  rw [hside, signalCycle_apply]

/-- The abstract boundary shift above is exactly the face step on
the embedded 24-position exterior boundary of every guarded crossing
in the literal forest. -/
theorem literalCellForestCode_boundaryShift
    (requests : List ((ℕ × ℕ) × Bool))
    (point : Fin requests.length × Fin 24) :
    (literalCellForestCode requests).faceRotation
        (crossingOuterDart requests point.1 point.2) =
      crossingOuterDart requests
        (boundaryShift requests.length point).1
        (boundaryShift requests.length point).2 := by
  simpa [boundaryShift] using
    literalCellForestCode_crossingBoundaryStep requests point

end Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinProgram
