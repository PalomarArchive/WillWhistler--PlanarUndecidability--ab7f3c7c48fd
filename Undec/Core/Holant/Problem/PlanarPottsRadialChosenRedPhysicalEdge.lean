module

public import Undec.Core.Holant.Problem.PlanarPottsRadialChosenBluePhysicalEdge

/-!
# Red matching edges in the joined physical radial map

An interior split site's two main vertices are joined by a red edge.
At a boundary port, the main vertex's red edge goes to the numbered
leaf, which is later paired with another source port by a rotation
join. These are the physical counterparts of the red slot matching.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

theorem radialSourceJoinedMap_pairing_red_internal
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (tile : Fin code.edgeCount)
    (site : RadialRedSite k) (side : Bool) :
    (radialSourceJoinedMap code hwell k hk).pairing
        (radialJoinedMainDart code hwell k hk tile
          (.inr (site, side)) 2) =
      radialJoinedMainDart code hwell k hk tile
        (.inr (site, !side)) 2 := by
  have hpair := radialSourceJoinedMap_pairing code hwell k hk
    (radialJoinedMainDart code hwell k hk tile
      (.inr (site, side)) 2)
  change (radialSourceJoinedMap code hwell k hk).pairing
      (radialRepeatedDart k hk code.edgeCount tile
        (radialTileDartNumberEquiv k
          (.inl ((.inr (site, side)), 2)))) =
    (repeatedRadialTileMapCode k hk code.edgeCount).pairing
      (radialRepeatedDart k hk code.edgeCount tile
        (radialTileDartNumberEquiv k
          (.inl ((.inr (site, side)), 2)))) at hpair
  rw [radialRepeatedDart_pairing,
    radialTileArithmeticMapCode_pairing_encode] at hpair
  simpa [radialJoinedMainDart, radialTileDartMate] using hpair

theorem radialSourceJoinedMap_pairing_red_boundary
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (tile : Fin code.edgeCount)
    (port : RadialBoundaryPort k) :
    (radialSourceJoinedMap code hwell k hk).pairing
        (radialJoinedMainDart code hwell k hk tile (.inl port) 2) =
      radialRepeatedDart k hk code.edgeCount tile
        (radialLocalLeafDart k port) := by
  have hpair := radialSourceJoinedMap_pairing code hwell k hk
    (radialJoinedMainDart code hwell k hk tile (.inl port) 2)
  change (radialSourceJoinedMap code hwell k hk).pairing
      (radialRepeatedDart k hk code.edgeCount tile
        (radialTileDartNumberEquiv k
          (.inl ((.inl port), 2)))) =
    (repeatedRadialTileMapCode k hk code.edgeCount).pairing
      (radialRepeatedDart k hk code.edgeCount tile
        (radialTileDartNumberEquiv k
          (.inl ((.inl port), 2)))) at hpair
  rw [radialRepeatedDart_pairing,
    radialTileArithmeticMapCode_pairing_encode] at hpair
  simpa [radialJoinedMainDart, radialLocalLeafDart,
    radialTileDartMate] using hpair

end Undec.Core.Holant.Problem
