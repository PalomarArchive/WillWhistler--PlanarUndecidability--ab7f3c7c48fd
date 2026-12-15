module

public import Undec.Core.Holant.Problem.PlanarPottsRadialBoundarySlots

/-!
# Internal red split edges as blue-cycle slots

The two halves of an interior checkerboard vertex have explicit
indices in the blue-only tile. On an even `u` rail, the red edge
joins adjacent bands; on an odd `u` middle, it joins the two middle
rows of one band. This identifies endpoints, without asserting that
the red chord can yet be inserted in a plane `MapCode`.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- Northeast endpoint of an indexed internal red edge. -/
def radialRedSiteNortheastSlot {k : ℕ}
    (site : RadialRedSite k) : RadialTileSlot k :=
  match site with
  | .inl (a, b) =>
      (⟨a.val + 1, by have := a.isLt; omega⟩,
        (⟨0, by omega⟩, b))
  | .inr (a, b) =>
      (a, (⟨3, by omega⟩,
        ⟨b.val + 1, by have := b.isLt; omega⟩))

/-- Southwest endpoint of an indexed internal red edge. -/
def radialRedSiteSouthwestSlot {k : ℕ}
    (site : RadialRedSite k) : RadialTileSlot k :=
  match site with
  | .inl (a, b) =>
      (⟨a.val, by have := a.isLt; omega⟩,
        (⟨1, by omega⟩, b))
  | .inr (a, b) =>
      (a, (⟨2, by omega⟩,
        ⟨b.val + 1, by have := b.isLt; omega⟩))

theorem radialRedSiteNortheastSlot_half {k : ℕ}
    (site : RadialRedSite k) :
    radialTileSlotHalf (radialRedSiteNortheastSlot site) =
      radialRedSiteNortheast site := by
  rcases site with ⟨a, b⟩ | ⟨a, b⟩
  all_goals
    apply RadialSquareHalf.ext
    · apply RadialSquareVertex.ext
      · simp [radialRedSiteNortheastSlot, radialTileSlotHalf,
          radialBandSlotHalf, radialBandLeft,
          radialBandMiddleNortheast,
          radialRedSiteNortheast, radialRedSiteVertex] <;>
          omega
      · simp [radialRedSiteNortheastSlot, radialTileSlotHalf,
          radialBandSlotHalf, radialBandLeft,
          radialBandMiddleNortheast,
          radialRedSiteNortheast, radialRedSiteVertex] <;>
          omega
    · simp [radialRedSiteNortheastSlot, radialTileSlotHalf,
        radialBandSlotHalf, radialBandLeft,
        radialBandMiddleNortheast,
        radialRedSiteNortheast]

theorem radialRedSiteSouthwestSlot_half {k : ℕ}
    (site : RadialRedSite k) :
    radialTileSlotHalf (radialRedSiteSouthwestSlot site) =
      radialRedSiteSouthwest site := by
  rcases site with ⟨a, b⟩ | ⟨a, b⟩
  · have hnotlast : a.val + 1 ≠ k := by
      have := a.isLt
      omega
    apply RadialSquareHalf.ext
    · apply RadialSquareVertex.ext
      · simp [radialRedSiteSouthwestSlot, radialTileSlotHalf,
          radialBandSlotHalf, radialBandRight,
          radialRedSiteSouthwest, radialRedSiteVertex]
      · simp [radialRedSiteSouthwestSlot, radialTileSlotHalf,
          radialBandSlotHalf, radialBandRight,
          radialRedSiteSouthwest, radialRedSiteVertex]
    · simp [radialRedSiteSouthwestSlot, radialTileSlotHalf,
        radialBandSlotHalf, radialBandRight, hnotlast,
        radialRedSiteSouthwest]
  · apply RadialSquareHalf.ext
    · apply RadialSquareVertex.ext
      · simp [radialRedSiteSouthwestSlot, radialTileSlotHalf,
          radialBandSlotHalf, radialBandMiddleSouthwest,
          radialRedSiteSouthwest, radialRedSiteVertex]
      · simp [radialRedSiteSouthwestSlot, radialTileSlotHalf,
          radialBandSlotHalf, radialBandMiddleSouthwest,
          radialRedSiteSouthwest, radialRedSiteVertex];
          omega
    · simp [radialRedSiteSouthwestSlot, radialTileSlotHalf,
        radialBandSlotHalf, radialBandMiddleSouthwest,
        radialRedSiteSouthwest]

/-- Every internal red edge has two distinct blue-cycle endpoints. -/
theorem radialRedSiteSlots_ne {k : ℕ}
    (site : RadialRedSite k) :
    radialRedSiteNortheastSlot site ≠
      radialRedSiteSouthwestSlot site := by
  intro heq
  have hhalf := congrArg radialTileSlotHalf heq
  rw [radialRedSiteNortheastSlot_half,
    radialRedSiteSouthwestSlot_half] at hhalf
  exact radialRedSite_halves_ne site hhalf

end Undec.Core.Holant.Problem
