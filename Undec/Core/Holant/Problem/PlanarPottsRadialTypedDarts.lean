module

public import Undec.Core.Holant.Problem.PlanarPottsRadialRedMate
public import Undec.Core.Holant.Problem.PlanarPottsRadialBlueMapCode

/-!
# Typed darts of the full radial tile

Each blue-cycle vertex has three darts: outgoing blue, incoming blue,
and red. Each boundary red leg has one additional leaf dart. This
module defines the exact blue/red edge pairing on that typed carrier.
The local rotation and plane certificate are separate steps.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- Modes zero, one, two are outgoing blue, incoming blue, red. -/
abbrev RadialTileDart (k : ℕ) :=
  (RadialTileVertexLabel k × Fin 3) ⊕ RadialBoundaryPort k

/-- Blue successor expressed on the concrete full-tile vertex
labels. -/
noncomputable def radialTileBlueNextLabel (k : ℕ) (hk : 0 < k) :
    Equiv.Perm (RadialTileVertexLabel k) :=
  ((radialTileVertexLabelEquiv k hk).trans
    (radialTileFinalPerm k hk)).trans
    (radialTileVertexLabelEquiv k hk).symm

/-- Pair every outgoing blue dart with the incoming dart at its
successor; pair each interior red half with its mate; pair a boundary
red dart with its corresponding leaf. -/
noncomputable def radialTileDartMate (k : ℕ) (hk : 0 < k) :
    RadialTileDart k → RadialTileDart k
  | .inl (label, mode) =>
      if mode.val = 0 then
        .inl (radialTileBlueNextLabel k hk label, 1)
      else if mode.val = 1 then
        .inl ((radialTileBlueNextLabel k hk).symm label, 0)
      else match label with
        | .inl port => .inr port
        | .inr (site, side) => .inl (.inr (site, !side), 2)
  | .inr port => .inl (.inl port, 2)

theorem radialTileDartMate_involutive (k : ℕ) (hk : 0 < k) :
    Function.Involutive (radialTileDartMate k hk) := by
  intro dart
  rcases dart with ⟨label, mode⟩ | port
  · fin_cases mode
    · simp [radialTileDartMate]
    · simp [radialTileDartMate]
    · rcases label with port | ⟨site, side⟩
      · simp [radialTileDartMate]
      · cases side <;> simp [radialTileDartMate]
  · simp [radialTileDartMate]

theorem radialTileDartMate_ne (k : ℕ) (hk : 0 < k)
    (dart : RadialTileDart k) :
    radialTileDartMate k hk dart ≠ dart := by
  rcases dart with ⟨label, mode⟩ | port
  · fin_cases mode
    · simp [radialTileDartMate]
    · simp [radialTileDartMate]
    · rcases label with port | ⟨site, side⟩
      · simp [radialTileDartMate]
      · cases side <;> simp [radialTileDartMate]
  · simp [radialTileDartMate]

/-- The typed full-tile pairing is a fixed-point-free involution. -/
noncomputable def radialTilePairing (k : ℕ) (hk : 0 < k) :
    Equiv.Perm (RadialTileDart k) where
  toFun := radialTileDartMate k hk
  invFun := radialTileDartMate k hk
  left_inv := radialTileDartMate_involutive k hk
  right_inv := radialTileDartMate_involutive k hk

/-- The full tile has `12k²+4k` darts before any global gluing. -/
theorem radialTileDart_card (k : ℕ) (hk : 0 < k) :
    Fintype.card (RadialTileDart k) = 12 * k * k + 4 * k := by
  classical
  simp only [RadialTileDart, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin]
  simp
  have hpred : k - 1 + 1 = k := by omega
  nlinarith

end Undec.Core.Holant.Problem
