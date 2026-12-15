module

public import Undec.Core.Holant.Problem.PlanarPottsRadialTileVertexPartition

/-!
# Red mate on the blue-cycle vertex carrier

Interior sites have exactly two halves, joined by one red edge.
Boundary ports instead receive red legs. The checked vertex
partition transports this partial matching to a total involution
on blue-cycle slots, with boundary ports as its fixed points.

The construction only pairs vertices. A full `MapCode` still needs
rotation slots for these edges and a plane certificate.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- Swap the two halves of an interior red site and fix each boundary
port. -/
def radialTileVertexLabelFlip (k : ℕ) :
    Equiv.Perm (RadialTileVertexLabel k) where
  toFun
    | .inl port => .inl port
    | .inr (site, side) => .inr (site, !side)
  invFun
    | .inl port => .inl port
    | .inr (site, side) => .inr (site, !side)
  left_inv := by
    intro label
    rcases label with port | ⟨site, side⟩
    · rfl
    · cases side <;> rfl
  right_inv := by
    intro label
    rcases label with port | ⟨site, side⟩
    · rfl
    · cases side <;> rfl

theorem radialTileVertexLabelFlip_involutive (k : ℕ) :
    Function.Involutive (radialTileVertexLabelFlip k) := by
  intro label
  exact (radialTileVertexLabelFlip k).left_inv label

/-- The red endpoint pairing on the numbered blue-cycle carrier.
Fixed points are exactly boundary ports, where a red leg is needed. -/
noncomputable def radialTileRedMate (k : ℕ) (hk : 0 < k) :
    Equiv.Perm (RadialTileSlot k) :=
  ((radialTileVertexLabelEquiv k hk).symm.trans
    (radialTileVertexLabelFlip k)).trans
    (radialTileVertexLabelEquiv k hk)

theorem radialTileRedMate_apply_label (k : ℕ) (hk : 0 < k)
    (label : RadialTileVertexLabel k) :
    radialTileRedMate k hk
      (radialTileVertexLabelSlot hk label) =
      radialTileVertexLabelSlot hk
        (radialTileVertexLabelFlip k label) := by
  simp [radialTileRedMate, radialTileVertexLabelEquiv]

theorem radialTileRedMate_boundary (k : ℕ) (hk : 0 < k)
    (port : RadialBoundaryPort k) :
    radialTileRedMate k hk (radialBoundaryPortSlot hk port) =
      radialBoundaryPortSlot hk port := by
  simpa [radialTileVertexLabelSlot, radialTileVertexLabelFlip]
    using radialTileRedMate_apply_label k hk (.inl port)

theorem radialTileRedMate_northeast (k : ℕ) (hk : 0 < k)
    (site : RadialRedSite k) :
    radialTileRedMate k hk (radialRedSiteNortheastSlot site) =
      radialRedSiteSouthwestSlot site := by
  simpa [radialTileVertexLabelSlot, radialTileVertexLabelFlip]
    using radialTileRedMate_apply_label k hk (.inr (site, false))

theorem radialTileRedMate_southwest (k : ℕ) (hk : 0 < k)
    (site : RadialRedSite k) :
    radialTileRedMate k hk (radialRedSiteSouthwestSlot site) =
      radialRedSiteNortheastSlot site := by
  simpa [radialTileVertexLabelSlot, radialTileVertexLabelFlip]
    using radialTileRedMate_apply_label k hk (.inr (site, true))

theorem radialTileRedMate_involutive (k : ℕ) (hk : 0 < k) :
    Function.Involutive (radialTileRedMate k hk) := by
  intro slot
  let label := (radialTileVertexLabelEquiv k hk).symm slot
  have hslot : radialTileVertexLabelSlot hk label = slot := by
    exact (radialTileVertexLabelEquiv k hk).apply_symm_apply slot
  rw [← hslot, radialTileRedMate_apply_label,
    radialTileRedMate_apply_label,
    radialTileVertexLabelFlip_involutive]

/-- The fixed points of the red mate are precisely the sites for
boundary red legs. No interior split half is left unmatched. -/
theorem radialTileRedMate_fixed_iff_boundary
    (k : ℕ) (hk : 0 < k) (slot : RadialTileSlot k) :
    radialTileRedMate k hk slot = slot ↔
      ∃ port : RadialBoundaryPort k,
        radialBoundaryPortSlot hk port = slot := by
  constructor
  · intro hfix
    let label := (radialTileVertexLabelEquiv k hk).symm slot
    have hslot : radialTileVertexLabelSlot hk label = slot :=
      (radialTileVertexLabelEquiv k hk).apply_symm_apply slot
    have hlabel : radialTileVertexLabelFlip k label = label := by
      apply (radialTileVertexLabelEquiv k hk).injective
      calc
        radialTileVertexLabelSlot hk
            (radialTileVertexLabelFlip k label) =
            radialTileRedMate k hk
              (radialTileVertexLabelSlot hk label) :=
          (radialTileRedMate_apply_label k hk label).symm
        _ = radialTileRedMate k hk slot := by rw [hslot]
        _ = slot := hfix
        _ = radialTileVertexLabelSlot hk label := hslot.symm
    rcases label with port | ⟨site, side⟩
    · exact ⟨port, hslot⟩
    · cases side <;> simp [radialTileVertexLabelFlip] at hlabel
  · rintro ⟨port, rfl⟩
    exact radialTileRedMate_boundary k hk port

end Undec.Core.Holant.Problem
