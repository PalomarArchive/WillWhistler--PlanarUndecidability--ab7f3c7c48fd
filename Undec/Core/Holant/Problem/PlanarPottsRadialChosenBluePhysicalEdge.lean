module

public import Undec.Core.Holant.Problem.PlanarPottsRadialChosenBlueMatching
public import Undec.Core.Holant.Problem.PlanarPottsRadialBlueEdgePairing

/-!
# Chosen blue matching edges in the joined physical map

The abstract selected blue mate is witnessed by an actual blue edge
of the compact joined radial map. The outgoing edge is used when its
slot has the chosen phase; otherwise the incoming edge from the
previous slot is used.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

theorem radialSourceJoinedMap_pairing_chosenBlue_out
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) (vertical : Bool)
    (tile : Fin code.edgeCount) (slot : RadialTileSlot k)
    (hphase : radialTileBlueVertical slot = vertical) :
    (radialSourceJoinedMap code hwell k hk).pairing
        (radialJoinedBlueSlotDart code hwell k hk tile slot 0) =
      radialJoinedBlueSlotDart code hwell k hk tile
        (radialTileChosenBlueMate k hk vertical slot) 1 := by
  rw [radialTileChosenBlueMate, ite_eq_left hphase]
  exact radialSourceJoinedMap_pairing_blue_out
    code hwell k hk tile slot

theorem radialSourceJoinedMap_pairing_chosenBlue_in
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) (vertical : Bool)
    (tile : Fin code.edgeCount) (slot : RadialTileSlot k)
    (hphase : radialTileBlueVertical slot ≠ vertical) :
    (radialSourceJoinedMap code hwell k hk).pairing
        (radialJoinedBlueSlotDart code hwell k hk tile slot 1) =
      radialJoinedBlueSlotDart code hwell k hk tile
        (radialTileChosenBlueMate k hk vertical slot) 0 := by
  rw [radialTileChosenBlueMate, ite_eq_right hphase]
  exact radialSourceJoinedMap_pairing_blue_in
    code hwell k hk tile slot

end Undec.Core.Holant.Problem
