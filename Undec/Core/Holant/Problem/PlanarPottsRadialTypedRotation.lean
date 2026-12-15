module

public import Undec.Core.Holant.Problem.PlanarPottsRadialTypedDarts

/-!
# Local rotation of the full radial tile

The full tile has one red dart at each blue-cycle vertex. Its insertion
corner is determined by the checkerboard site: side one on every
boundary port and on even-`u` interior sites below the special top
row; side zero on all other interior sites. The two ends of each
internal red edge choose the same side. The finite direct-map gate
checks this convention through width eight.

This module constructs the typed rotation permutation. The all-width
face-orbit count and outer-face port order remain to be proved.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- Which of the two blue-cycle face corners receives a red dart. -/
def radialTileRedSide {k : ℕ} :
    RadialTileVertexLabel k → Bool
  | .inl _ => true
  | .inr (.inl (_, b), _) => decide (b.val < k - 1)
  | .inr (.inr _, _) => false

theorem radialTileRedSide_same_internal {k : ℕ}
    (site : RadialRedSite k) :
    radialTileRedSide (.inr (site, false)) =
      radialTileRedSide (.inr (site, true)) := by
  rcases site with ⟨a, b⟩ | ⟨a, b⟩ <;>
    rfl

/-- Modes zero, one, two are outgoing blue, incoming blue, and red.
For side one the cycle is `out→red→in→out`; for side zero it is
`out→in→red→out`. -/
def radialTileLocalRotate (side : Bool) (mode : Fin 3) : Fin 3 :=
  if mode.val = 0 then
    if side then 2 else 1
  else if mode.val = 1 then
    if side then 0 else 2
  else if side then 1 else 0

theorem radialTileLocalRotate_inverse (side : Bool)
    (mode : Fin 3) :
    radialTileLocalRotate (!side)
      (radialTileLocalRotate side mode) = mode := by
  cases side <;> fin_cases mode <;>
    rfl

theorem radialTileLocalRotate_ne (side : Bool)
    (mode : Fin 3) :
    radialTileLocalRotate side mode ≠ mode := by
  cases side <;> fin_cases mode <;>
    decide

theorem radialTileLocalRotate_three (side : Bool)
    (mode : Fin 3) :
    radialTileLocalRotate side
      (radialTileLocalRotate side
        (radialTileLocalRotate side mode)) = mode := by
  cases side <;> fin_cases mode <;>
    rfl

/-- Every main vertex has a three-cycle rotation; every leaf has a
one-cycle rotation. -/
def radialTileRotation (k : ℕ) :
    Equiv.Perm (RadialTileDart k) where
  toFun
    | .inl (label, mode) =>
        .inl (label, radialTileLocalRotate (radialTileRedSide label) mode)
    | .inr port => .inr port
  invFun
    | .inl (label, mode) =>
        .inl (label, radialTileLocalRotate (!radialTileRedSide label) mode)
    | .inr port => .inr port
  left_inv := by
    intro dart
    rcases dart with ⟨label, mode⟩ | port
    · exact congrArg (fun m => Sum.inl (label, m))
        (radialTileLocalRotate_inverse (radialTileRedSide label) mode)
    · rfl
  right_inv := by
    intro dart
    rcases dart with ⟨label, mode⟩ | port
    · have h := radialTileLocalRotate_inverse
        (!radialTileRedSide label) mode
      simpa using congrArg
        (fun m : Fin 3 => (Sum.inl (label, m) : RadialTileDart k)) h
    · rfl

theorem radialTileRotation_leaf (k : ℕ)
    (port : RadialBoundaryPort k) :
    radialTileRotation k (.inr port) = .inr port := rfl

theorem radialTileRotation_main (k : ℕ)
    (label : RadialTileVertexLabel k) (mode : Fin 3) :
    radialTileRotation k (.inl (label, mode)) =
      .inl (label,
        radialTileLocalRotate (radialTileRedSide label) mode) := rfl

/-- The face step first crosses a paired edge and then advances in
the local vertex rotation, matching the public `MapCode` convention. -/
noncomputable def radialTileFacePermutation (k : ℕ) (hk : 0 < k) :
    Equiv.Perm (RadialTileDart k) :=
  (radialTilePairing k hk).trans (radialTileRotation k)

theorem radialTileFacePermutation_apply (k : ℕ) (hk : 0 < k)
    (dart : RadialTileDart k) :
    radialTileFacePermutation k hk dart =
      radialTileRotation k (radialTilePairing k hk dart) := rfl

end Undec.Core.Holant.Problem
