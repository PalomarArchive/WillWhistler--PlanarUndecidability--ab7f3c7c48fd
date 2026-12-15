module

public import Undec.Core.Holant.Problem.PlanarPottsRadialBoundaryReturnOrder

/-!
# Internal slots between adjacent radial boundary ports

Boundary red leaves attach only at the boundary-labelled blue slots.
Each two-step transition between adjacent ports passes through an
internal red endpoint, which is distinct from every boundary slot.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- A boundary slot differs from every northeast internal red endpoint. -/
theorem radialBoundaryPortSlot_ne_redNortheast
    (k : ℕ) (hk : 0 < k)
    (port : RadialBoundaryPort k) (site : RadialRedSite k) :
    radialBoundaryPortSlot hk port ≠
      radialRedSiteNortheastSlot site := by
  intro h
  have heq :
      (radialTileVertexLabelEquiv k hk) (.inl port) =
      (radialTileVertexLabelEquiv k hk) (.inr (site, false)) := h
  have hlabel := (radialTileVertexLabelEquiv k hk).injective heq
  cases hlabel

/-- A boundary slot differs from every southwest internal red endpoint. -/
theorem radialBoundaryPortSlot_ne_redSouthwest
    (k : ℕ) (hk : 0 < k)
    (port : RadialBoundaryPort k) (site : RadialRedSite k) :
    radialBoundaryPortSlot hk port ≠
      radialRedSiteSouthwestSlot site := by
  intro h
  have heq :
      (radialTileVertexLabelEquiv k hk) (.inl port) =
      (radialTileVertexLabelEquiv k hk) (.inr (site, true)) := h
  have hlabel := (radialTileVertexLabelEquiv k hk).injective heq
  cases hlabel



/-- A blue-cycle slot carrying a boundary red leaf. -/
def radialTileIsBoundarySlot (k : ℕ) (hk : 0 < k)
    (slot : RadialTileSlot k) : Prop :=
  ∃ port, radialBoundaryPortSlot hk port = slot

/-- The intermediate slot on side one carries an internal red endpoint. -/
theorem radialTileInReturn_side1_intermediate_not_boundary
    (k : ℕ) (hk : 0 < k) (a : Fin (k - 1)) :
    ¬radialTileIsBoundarySlot k hk
      (⟨a.val + 1, by have := a.isLt; omega⟩,
        (0, ⟨0, hk⟩)) := by
  rintro ⟨port, h⟩
  apply radialBoundaryPortSlot_ne_redNortheast k hk port
    (Sum.inl (a, ⟨0, hk⟩) : RadialRedSite k)
  simpa [radialRedSiteNortheastSlot] using h

/-- The intermediate slot on side two carries an internal red endpoint. -/
theorem radialTileInReturn_side2_intermediate_not_boundary
    (k : ℕ) (hk : 0 < k) (b : Fin (k - 1)) :
    ¬radialTileIsBoundarySlot k hk
      (⟨0, hk⟩,
        (2, ⟨b.val + 1, by have := b.isLt; omega⟩)) := by
  rintro ⟨port, h⟩
  apply radialBoundaryPortSlot_ne_redSouthwest k hk port
    (Sum.inr (⟨0, hk⟩, b) : RadialRedSite k)
  simpa [radialRedSiteSouthwestSlot] using h

/-- The intermediate slot on side zero carries an internal red endpoint. -/
theorem radialTileInReturn_side0_intermediate_not_boundary
    (k : ℕ) (hk : 0 < k) (b : Fin (k - 1)) :
    ¬radialTileIsBoundarySlot k hk
      (⟨k - 1, by omega⟩,
        (3, ⟨b.val + 1, by have := b.isLt; omega⟩)) := by
  rintro ⟨port, h⟩
  apply radialBoundaryPortSlot_ne_redNortheast k hk port
    (Sum.inr (⟨k - 1, by omega⟩, b) : RadialRedSite k)
  simpa [radialRedSiteNortheastSlot] using h

/-- The intermediate slot on side three carries an internal red endpoint. -/
theorem radialTileInReturn_side3_intermediate_not_boundary
    (k : ℕ) (hk : 0 < k) (b : Fin (k - 1)) :
    ¬radialTileIsBoundarySlot k hk
      (⟨k - b.val - 1 - 1, by have := b.isLt; omega⟩,
        (1, ⟨k - 1, by omega⟩)) := by
  rintro ⟨port, h⟩
  apply radialBoundaryPortSlot_ne_redSouthwest k hk port
    (Sum.inl
      (⟨k - b.val - 1 - 1, by have := b.isLt; omega⟩,
        ⟨k - 1, by omega⟩) : RadialRedSite k)
  simpa [radialRedSiteSouthwestSlot] using h

end Undec.Core.Holant.Problem
