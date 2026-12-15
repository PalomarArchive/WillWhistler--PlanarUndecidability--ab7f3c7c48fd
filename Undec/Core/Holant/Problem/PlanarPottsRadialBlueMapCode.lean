module

public import Undec.Core.Holant.Problem.PlanarPottsRadialFinalBlueConnected
public import Undec.Core.Holant.Problem.PlanarPottsCycleMapPlane
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Numbered blue cycle map at every positive radial width

The final target-swapped successor is a single cycle on the typed
slots `Fin k × (Fin 4 × Fin k)`. A fixed arithmetic product encoding
maps these slots to `Fin (k*(4*k))`; the direct cycle construction
then gives a plane `MapCode` with `8k²` darts.

This is the blue-only tile. Red split edges, boundary legs, and the
full planar disk tile remain separate.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation

/-- Numeric product encoding `(band·4+row)·k+position`. -/
def radialTileSlotIndexEquiv (k : ℕ) :
    RadialTileSlot k ≃ Fin (k * (4 * k)) :=
  (Equiv.prodCongr (Equiv.refl (Fin k))
    (finProdFinEquiv : Fin 4 × Fin k ≃ Fin (4 * k))).trans
      finProdFinEquiv

def radialTileFinalPerm (k : ℕ) (hk : 0 < k) :
    Equiv.Perm (RadialTileSlot k) :=
  radialBandSwitchPrefix (radialTileSlotNextPerm k hk)
    (radialTileSpecialRightTarget k hk)
    (radialTileSpecialLeftTarget k hk) (k - 1)

/-- The same successor on a canonical numeric edge index. -/
def radialTileIndexedPerm (k : ℕ) (hk : 0 < k) :
    Equiv.Perm (Fin (k * (4 * k))) :=
  ((radialTileSlotIndexEquiv k).symm.trans
    (radialTileFinalPerm k hk)).trans
    (radialTileSlotIndexEquiv k)

theorem radialTileIndexedPerm_intertwines
    (k : ℕ) (hk : 0 < k) (slot : RadialTileSlot k) :
    radialTileSlotIndexEquiv k (radialTileFinalPerm k hk slot) =
      radialTileIndexedPerm k hk
        (radialTileSlotIndexEquiv k slot) := by
  simp [radialTileIndexedPerm]

/-- The public blue-only tile code, with one edge for each typed
successor slot. -/
def radialTileBlueMapCode (k : ℕ) (hk : 0 < k) : MapCode :=
  cycleMapCode (radialTileIndexedPerm k hk)

theorem radialTileBlueMapCode_dartCount
    (k : ℕ) (hk : 0 < k) :
    (radialTileBlueMapCode k hk).dartCount = 8 * k * k := by
  change (k * (4 * k)) * 2 = 8 * k * k
  ring

/-- The numbered blue-only code is a connected plane map for every
positive width, including `k=1`. -/
theorem radialTileBlueMapCode_isPlane
    (k : ℕ) (hk : 0 < k) :
    (radialTileBlueMapCode k hk).IsPlane := by
  let base : RadialTileSlot k :=
    (⟨0, hk⟩, (2, ⟨0, hk⟩))
  let indexedBase := radialTileSlotIndexEquiv k base
  apply cycleMapCode_isPlane
    (radialTileIndexedPerm k hk) indexedBase
  intro indexed
  let slot := (radialTileSlotIndexEquiv k).symm indexed
  have hsame : (radialTileFinalPerm k hk).SameCycle base slot :=
    sameCycle_of_orbitCount_one
      (radialTileFinalPerm k hk)
      (radialTileSwitchPrefix_orbitCount_one k hk)
      base slot
  have htransport :=
    (sameCycle_congr (radialTileSlotIndexEquiv k)
      (radialTileIndexedPerm_intertwines k hk)
      base slot).mp hsame
  simpa [indexedBase, slot] using htransport

/-- Exact blue-only map counts. -/
theorem radialTileBlueMapCode_counts
    (k : ℕ) (hk : 0 < k) :
    (radialTileBlueMapCode k hk).vertexCount = 4 * k * k ∧
    (radialTileBlueMapCode k hk).edgeCount = 4 * k * k ∧
    (radialTileBlueMapCode k hk).faceCount = 2 := by
  have hv : (radialTileBlueMapCode k hk).vertexCount =
      k * (4 * k) := cycleMapCode_vertexCount _
  have hv' : (radialTileBlueMapCode k hk).vertexCount =
      4 * k * k := by
    rw [hv]
    ring
  have he : (radialTileBlueMapCode k hk).edgeCount =
      4 * k * k := by
    rw [MapCode.edgeCount, radialTileBlueMapCode_dartCount]
    calc
      (8 * k * k) / 2 = ((4 * k * k) * 2) / 2 := by
        congr 1
        ring
      _ = 4 * k * k := by simp
  have hplane := radialTileBlueMapCode_isPlane k hk
  have heuler := hplane.2.2.2
  change ((radialTileBlueMapCode k hk).vertexCount : ℤ) +
    (radialTileBlueMapCode k hk).faceCount -
    (radialTileBlueMapCode k hk).edgeCount = 2 at heuler
  rw [hv', he] at heuler
  exact ⟨hv', he, by omega⟩

end Undec.Core.Holant.Problem
