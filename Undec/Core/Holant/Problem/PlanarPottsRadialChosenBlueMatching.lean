module

public import Undec.Core.Holant.Problem.PlanarPottsRadialBlueAlternatingMatching
public import Undec.Core.Holant.Problem.PlanarPottsRadialTileVertexPartition

/-!
# The selected blue matching of a radial tile

Choosing the vertical or horizontal phase of the alternating blue
cycle gives one selected blue edge at every main vertex. Its endpoint
map is an involution. The red split matching is a second involution;
boundary ports are its fixed points.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- Follow the unique chosen blue edge incident to a tile vertex. -/
def radialTileChosenBlueMate
    (k : ℕ) (hk : 0 < k) (vertical : Bool)
    (slot : RadialTileSlot k) : RadialTileSlot k :=
  if radialTileBlueVertical slot = vertical then
    radialTileFinalPerm k hk slot
  else (radialTileFinalPerm k hk).symm slot

theorem radialTileChosenBlueMate_involutive
    (k : ℕ) (hk : 0 < k) (vertical : Bool) :
    Function.Involutive (radialTileChosenBlueMate k hk vertical) := by
  intro slot
  let next := radialTileFinalPerm k hk
  let colour : RadialTileSlot k → Bool := radialTileBlueVertical
  have hflip (point : RadialTileSlot k) :
      colour (next point) = !colour point :=
    radialTileBlueVertical_final_flip k hk point
  by_cases hselected : colour slot = vertical
  · have hnext : colour (next slot) ≠ vertical := by
      rw [hflip, hselected]
      cases vertical <;> decide
    change radialTileBlueVertical slot = vertical at hselected
    change radialTileBlueVertical
      (radialTileFinalPerm k hk slot) ≠ vertical at hnext
    simp [radialTileChosenBlueMate, hselected, hnext]
  · have hprev : colour (next.symm slot) = vertical := by
      have h := hflip (next.symm slot)
      rw [next.apply_symm_apply] at h
      cases vertical <;> cases hc : colour slot <;>
        cases hp : colour (next.symm slot) <;> simp_all
    change radialTileBlueVertical slot ≠ vertical at hselected
    change radialTileBlueVertical
      ((radialTileFinalPerm k hk).symm slot) = vertical at hprev
    simp [radialTileChosenBlueMate, hselected, hprev]

/-- The selected blue endpoint permutation. -/
def radialTileChosenBluePairing
    (k : ℕ) (hk : 0 < k) (vertical : Bool) :
    Equiv.Perm (RadialTileSlot k) where
  toFun := radialTileChosenBlueMate k hk vertical
  invFun := radialTileChosenBlueMate k hk vertical
  left_inv := radialTileChosenBlueMate_involutive k hk vertical
  right_inv := radialTileChosenBlueMate_involutive k hk vertical

/-- A boundary port has no local red mate; an internal split site's
two halves are joined by one red edge. -/
def radialTileRedLabelMate {k : ℕ} :
    RadialTileVertexLabel k → RadialTileVertexLabel k
  | .inl port => .inl port
  | .inr (site, side) => .inr (site, !side)

theorem radialTileRedLabelMate_involutive (k : ℕ) :
    Function.Involutive
      (radialTileRedLabelMate (k := k)) := by
  intro label
  rcases label with port | ⟨site, side⟩
  · rfl
  · cases side <;> rfl

def radialTileRedLabelPairing (k : ℕ) :
    Equiv.Perm (RadialTileVertexLabel k) where
  toFun := radialTileRedLabelMate
  invFun := radialTileRedLabelMate
  left_inv := radialTileRedLabelMate_involutive k
  right_inv := radialTileRedLabelMate_involutive k

/-- Red matching transported to the blue-cycle slot numbering. -/
noncomputable def radialTileRedSlotPairing
    (k : ℕ) (hk : 0 < k) :
    Equiv.Perm (RadialTileSlot k) :=
  (radialTileVertexLabelEquiv k hk).symm.trans
    (radialTileRedLabelPairing k) |>.trans
      (radialTileVertexLabelEquiv k hk)

theorem radialTileRedSlotPairing_boundary
    (k : ℕ) (hk : 0 < k)
    (port : RadialBoundaryPort k) :
    radialTileRedSlotPairing k hk
        (radialBoundaryPortSlot hk port) =
      radialBoundaryPortSlot hk port := by
  have hslot : radialBoundaryPortSlot hk port =
      radialTileVertexLabelEquiv k hk (.inl port) := by
    apply (radialTileSlotHalf_bijective k hk).1
    rw [radialBoundaryPortSlot_half hk]
    exact (radialTileVertexLabelSlot_half hk (.inl port)).symm
  rw [hslot]
  simp only [radialTileRedSlotPairing, Equiv.trans_apply,
    Equiv.symm_apply_apply]
  rfl

/-- The two width-one blue matchings on the four boundary sides. -/
def radialK1PortSideMate (vertical : Bool) : Equiv.Perm (Fin 4) :=
  if vertical then
    Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3
  else
    Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2

/-- At width one, the physical selected blue edge joins exactly the
expected two boundary ports: vertical pairs `hr` with `rt` and `tl`
with `lh`; horizontal pairs `hr` with `lh` and `rt` with `tl`. -/
theorem radialTileChosenBlueMate_k1_boundary
    (vertical : Bool) (port : RadialBoundaryPort 1) :
    radialTileChosenBlueMate 1 (by decide) vertical
        (radialBoundaryPortSlot (by decide) port) =
      radialBoundaryPortSlot (by decide)
        (radialK1PortSideMate vertical port.1, port.2) := by
  rcases port with ⟨side, index⟩
  fin_cases vertical <;> fin_cases side <;> fin_cases index <;> decide

end Undec.Core.Holant.Problem
