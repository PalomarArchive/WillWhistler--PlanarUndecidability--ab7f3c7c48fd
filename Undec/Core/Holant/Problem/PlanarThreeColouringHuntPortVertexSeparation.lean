module

public import Undec.Core.Holant.Problem.PlanarThreeColouringHuntTwoCellMarkedBoundary
public import Undec.Core.Holant.Problem.PlanarThreeColouringHuntWeakCrossoverAudit
public import Mathlib.Tactic

/-!
# Distinct physical vertices at the four Hunt boundary ports

Each W,N,E,S port is an actual different vertex of its 64- or
66-dart cell. The global join scheduler uses each side at most once;
this local fact is the other input for successive vertex-orbit
separation. It says nothing about face placement after a global join.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

private def huntSideLabel (side : Fin 4) : Fin 17 :=
  ⟨side.val, by omega⟩

private theorem huntWeakPort_label (side : Fin 4) :
    huntWeakCrossoverDartVertex (huntWeakCrossoverPort side) =
      huntSideLabel side := by
  fin_cases side <;> rfl

/-- The two added darts are labelled by their old endpoint vertices. -/
private def huntMarkedDartVertex (dart : Fin 66) : Fin 17 :=
  if h : dart.val < 64 then
    huntWeakCrossoverDartVertex ⟨dart.val, h⟩
  else if dart.val = 64 then 0 else 1

private theorem huntMarkedDartVertex_rotation (dart : Fin 66) :
    huntMarkedDartVertex (huntMarkedCellCode.rotation dart) =
      huntMarkedDartVertex dart := by
  fin_cases dart <;> rfl

private theorem huntMarkedPort_label (side : Fin 4) :
    huntMarkedDartVertex (huntMarkedCellPort side) =
      huntSideLabel side := by
  fin_cases side <;> rfl

theorem huntOptionalMarkedCellPort_notSameVertex
    (marked : Bool) (first second : Fin 4)
    (hne : first ≠ second) :
    ¬ ((huntOptionalMarkedCellInput marked).val.rotationPermutation
        (huntOptionalMarkedCellInput marked).property.1).SameCycle
        (huntOptionalMarkedCellPort marked first)
        (huntOptionalMarkedCellPort marked second) := by
  cases marked with
  | false =>
      intro hsame
      have hlabels := (huntWeakCrossover_sameVertex_iff
        (huntWeakCrossoverPort first)
        (huntWeakCrossoverPort second)).mp hsame
      rw [huntWeakPort_label, huntWeakPort_label] at hlabels
      exact hne (Fin.ext (by
        simpa [huntSideLabel] using congrArg Fin.val hlabels))
  | true =>
      intro hsame
      have hlabels := colouring_eq_of_sameCycle
        (huntMarkedCellCode.rotationPermutation
          huntMarkedCellCode_isPlane.1)
        huntMarkedDartVertex
        (fun dart => huntMarkedDartVertex_rotation dart)
        hsame
      change huntMarkedDartVertex (huntMarkedCellPort first) =
        huntMarkedDartVertex (huntMarkedCellPort second) at hlabels
      rw [huntMarkedPort_label, huntMarkedPort_label] at hlabels
      exact hne (Fin.ext (by
        simpa [huntSideLabel] using congrArg Fin.val hlabels))

end Undec.Core.Holant.Problem
