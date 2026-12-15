module

public import Undec.Core.Holant.Problem.PlanarPottsRadialFinalSuccessorTable

/-!
# Blue first-return permutations on explicit radial slots

Transporting the typed first-return permutations to the slot carrier
exposes their two ingredients: the proved final blue successor and
the proved red mate. This leaves only a local insertion-side table
before the explicit four-cycle certificate can be checked in Lean.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- The insertion side of the uniquely labelled vertex at a blue
slot. -/
noncomputable def radialTileSlotRedSide
    (k : ℕ) (hk : 0 < k) (slot : RadialTileSlot k) : Bool :=
  radialTileRedSide ((radialTileVertexLabelEquiv k hk).symm slot)

theorem radialTileSlotRedSide_label
    (k : ℕ) (hk : 0 < k)
    (label : RadialTileVertexLabel k) :
    radialTileSlotRedSide k hk
        (radialTileVertexLabelSlot hk label) =
      radialTileRedSide label := by
  simp [radialTileSlotRedSide, radialTileVertexLabelEquiv]

/-- Red mating preserves the insertion side even at boundary fixed
points. -/
theorem radialTileSlotRedSide_mate
    (k : ℕ) (hk : 0 < k) (slot : RadialTileSlot k) :
    radialTileSlotRedSide k hk
        (radialTileRedMate k hk slot) =
      radialTileSlotRedSide k hk slot := by
  let label := (radialTileVertexLabelEquiv k hk).symm slot
  have hslot : radialTileVertexLabelSlot hk label = slot :=
    (radialTileVertexLabelEquiv k hk).apply_symm_apply slot
  rw [← hslot, radialTileRedMate_apply_label,
    radialTileSlotRedSide_label,
    radialTileSlotRedSide_label]
  exact radialTileRedSide_flip k label

/-- The outgoing blue first return expressed on slot indices. -/
noncomputable def radialTileOutBlueReturnSlot
    (k : ℕ) (hk : 0 < k) : Equiv.Perm (RadialTileSlot k) :=
  ((radialTileVertexLabelEquiv k hk).symm.trans
    (radialTileOutBlueReturn k hk)).trans
    (radialTileVertexLabelEquiv k hk)

/-- The incoming blue first return expressed on slot indices. -/
noncomputable def radialTileInBlueReturnSlot
    (k : ℕ) (hk : 0 < k) : Equiv.Perm (RadialTileSlot k) :=
  ((radialTileVertexLabelEquiv k hk).symm.trans
    (radialTileInBlueReturn k hk)).trans
    (radialTileVertexLabelEquiv k hk)

theorem radialTileOutBlueReturnSlot_apply
    (k : ℕ) (hk : 0 < k) (slot : RadialTileSlot k) :
    radialTileOutBlueReturnSlot k hk slot =
      if radialTileSlotRedSide k hk
          (radialTileFinalPerm k hk slot) = true then
        radialTileFinalPerm k hk slot
      else radialTileRedMate k hk
        (radialTileFinalPerm k hk slot) := by
  let e := radialTileVertexLabelEquiv k hk
  let label := e.symm slot
  have hslot : e label = slot := e.apply_symm_apply slot
  have hnext : e (radialTileBlueNextLabel k hk label) =
      radialTileFinalPerm k hk slot := by
    rw [← hslot]
    simp [radialTileBlueNextLabel, e]
  have hmate : e (radialTileVertexLabelFlip k
      (radialTileBlueNextLabel k hk label)) =
      radialTileRedMate k hk (radialTileFinalPerm k hk slot) := by
    rw [← hnext]
    exact (radialTileRedMate_apply_label k hk _).symm
  have hside : radialTileSlotRedSide k hk
      (radialTileFinalPerm k hk slot) =
      radialTileRedSide (radialTileBlueNextLabel k hk label) := by
    rw [← hnext]
    exact radialTileSlotRedSide_label k hk _
  change e (radialTileOutBlueReturn k hk label) = _
  rw [radialTileOutBlueReturn_apply, ← hside]
  split_ifs
  · exact hnext
  · exact hmate

theorem radialTileInBlueReturnSlot_apply
    (k : ℕ) (hk : 0 < k) (slot : RadialTileSlot k) :
    radialTileInBlueReturnSlot k hk slot =
      if radialTileSlotRedSide k hk
          ((radialTileFinalPerm k hk)⁻¹ slot) = true then
        radialTileRedMate k hk
          ((radialTileFinalPerm k hk)⁻¹ slot)
      else (radialTileFinalPerm k hk)⁻¹ slot := by
  let e := radialTileVertexLabelEquiv k hk
  let label := e.symm slot
  have hslot : e label = slot := e.apply_symm_apply slot
  have hprev : e ((radialTileBlueNextLabel k hk).symm label) =
      (radialTileFinalPerm k hk)⁻¹ slot := by
    rw [← hslot]
    simp [radialTileBlueNextLabel, e]
  have hmate : e (radialTileVertexLabelFlip k
      ((radialTileBlueNextLabel k hk).symm label)) =
      radialTileRedMate k hk
        ((radialTileFinalPerm k hk)⁻¹ slot) := by
    rw [← hprev]
    exact (radialTileRedMate_apply_label k hk _).symm
  have hside : radialTileSlotRedSide k hk
      ((radialTileFinalPerm k hk)⁻¹ slot) =
      radialTileRedSide
        ((radialTileBlueNextLabel k hk).symm label) := by
    rw [← hprev]
    exact radialTileSlotRedSide_label k hk _
  change e (radialTileInBlueReturn k hk label) = _
  rw [radialTileInBlueReturn_apply, ← hside]
  split_ifs
  · exact hmate
  · exact hprev

end Undec.Core.Holant.Problem
