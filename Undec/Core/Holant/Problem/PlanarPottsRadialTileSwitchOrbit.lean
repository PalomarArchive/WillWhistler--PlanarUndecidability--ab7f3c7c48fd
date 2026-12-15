module

public import Undec.Core.Holant.Problem.PlanarPottsRadialTileOrbit
public import Undec.Core.Holant.Problem.PlanarPottsRadialSpecialSwitch

/-!
# Target swaps between consecutive radial bands

The physical special split changes the outgoing successor of the old
right half in band `j` and the old left half in band `j+1`. Their old
successor *targets* are the northeast middle half of band `j` and the
bottom half of band `j+1`. Swapping those targets merges the two bands.

This file proves the resulting permutation has one orbit after all
`k−1` swaps. Comparing every step of that permutation with the edited
edge-occurrence graph is a separate geometric obligation.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Equiv Equiv.Perm
open Undec.Core.Holant.Source.Permutation

/-- Old target of the southwest right half's successor. -/
def radialTileSpecialRightTarget (k : ℕ) (hk : 0 < k)
    (j : ℕ) : RadialTileSlot k :=
  if hj : j + 1 < k then
    (⟨j, by omega⟩, (3, ⟨k - 1, by omega⟩))
  else
    (⟨0, hk⟩, (3, ⟨0, hk⟩))

/-- Old target of the northeast left half's successor. -/
def radialTileSpecialLeftTarget (k : ℕ) (hk : 0 < k)
    (j : ℕ) : RadialTileSlot k :=
  if hj : j + 1 < k then
    (⟨j + 1, hj⟩, (3, ⟨0, hk⟩))
  else
    (⟨0, hk⟩, (3, ⟨0, hk⟩))

theorem radialTileSpecialRightTarget_band
    (k : ℕ) (hk : 0 < k) (j : ℕ) (hj : j + 1 < k) :
    (radialTileSpecialRightTarget k hk j).1.val = j := by
  simp [radialTileSpecialRightTarget, hj]

theorem radialTileSpecialLeftTarget_band
    (k : ℕ) (hk : 0 < k) (j : ℕ) (hj : j + 1 < k) :
    (radialTileSpecialLeftTarget k hk j).1.val = j + 1 := by
  simp [radialTileSpecialLeftTarget, hj]

/-- The two targets lie in distinct initial bands. -/
theorem radialTileSpecialTargets_ne
    (k : ℕ) (hk : 0 < k) (j : ℕ) (hj : j + 1 < k) :
    radialTileSpecialRightTarget k hk j ≠
      radialTileSpecialLeftTarget k hk j := by
  intro h
  have hband := congrArg (fun slot : RadialTileSlot k => slot.1.val) h
  rw [radialTileSpecialRightTarget_band k hk j hj,
    radialTileSpecialLeftTarget_band k hk j hj] at hband
  omega

/-- The two old special halves, as slots of the whole tile. -/
def radialTileSpecialRightSlot (k j : ℕ) (hj : j + 1 < k) :
    RadialTileSlot k :=
  (⟨j, by omega⟩, (1, ⟨k - 1, by omega⟩))

def radialTileSpecialLeftSlot (k j : ℕ) (hj : j + 1 < k) :
    RadialTileSlot k :=
  (⟨j + 1, hj⟩, (0, ⟨k - 1, by omega⟩))

/-- The explicit old successor equation at the special split. -/
theorem radialTileSpecialRight_next
    (k j : ℕ) (hj : j + 1 < k) :
    radialTileSlotNextPerm k (by omega)
      (radialTileSpecialRightSlot k j hj) =
      radialTileSpecialRightTarget k (by omega) j := by
  have hkprev : 0 < k - 1 := by omega
  simpa [radialTileSpecialRightSlot,
    radialTileSpecialRightTarget, hj,
    radialTileSlotNextPerm_apply] using
      (radialBandSlotNext_right_step k (by omega)
        ⟨k - 1, by omega⟩ hkprev)

theorem radialTileSpecialLeft_next
    (k j : ℕ) (hj : j + 1 < k) :
    radialTileSlotNextPerm k (by omega)
      (radialTileSpecialLeftSlot k j hj) =
      radialTileSpecialLeftTarget k (by omega) j := by
  simpa [radialTileSpecialLeftSlot,
    radialTileSpecialLeftTarget, hj,
    radialTileSlotNextPerm_apply] using
      (radialBandSlotNext_left_last k (by omega))

/-- The names of the two special halves agree with the exact
grid-half carriers used by the physical edge edit. -/
theorem radialTileSpecialRight_half
    (k j : ℕ) (hj : j + 1 < k) :
    radialTileSlotHalf (radialTileSpecialRightSlot k j hj) =
      radialBandSpecialRight k j hj := by
  rfl

theorem radialTileSpecialLeft_half
    (k j : ℕ) (hj : j + 1 < k) :
    radialTileSlotHalf (radialTileSpecialLeftSlot k j hj) =
      radialBandSpecialLeft k j hj := by
  rfl

/-- The first swapped target is the source of the south edge,
which formerly entered the old right half. -/
theorem radialTileSpecialRightTarget_half
    (k j : ℕ) (hj : j + 1 < k) :
    radialTileSlotHalf
      (radialTileSpecialRightTarget k (by omega) j) =
      (radialBandSpecialSouthEdge k j hj).sourceHalf := by
  simpa [radialTileSlotHalf, radialTileSpecialRightTarget,
    radialBandSlotHalf, radialBandSpecialSouthEdge, hj,
    Nat.ne_of_gt (show 0 < k - 1 by omega)]
    using (radialBandRightLowerEdge_source_middle k j (k - 1)
      (by omega) (by omega) (by omega)).symm

/-- The second swapped target is the target of the north edge,
which formerly left the old left half. -/
theorem radialTileSpecialLeftTarget_half
    (k j : ℕ) (hj : j + 1 < k) :
    radialTileSlotHalf
      (radialTileSpecialLeftTarget k (by omega) j) =
      (radialBandSpecialNorthEdge k j hj).targetHalf := by
  simpa [radialTileSlotHalf, radialTileSpecialLeftTarget,
    radialBandSlotHalf, radialBandSpecialNorthEdge, hj] using
      (radialBandLeftBottomEdge_endpoints k (j + 1) hj).2.symm

/-- The exact abstract successor after one special split. The swap
is on the two old successor targets, not on the old special halves. -/
def radialTileSingleSwitchedPerm (k j : ℕ)
    (hj : j + 1 < k) : Equiv.Perm (RadialTileSlot k) :=
  swap (radialTileSpecialRightTarget k (by omega) j)
    (radialTileSpecialLeftTarget k (by omega) j) *
    radialTileSlotNextPerm k (by omega)

theorem radialTileSingleSwitchedPerm_right
    (k j : ℕ) (hj : j + 1 < k) :
    radialTileSingleSwitchedPerm k j hj
      (radialTileSpecialRightSlot k j hj) =
      radialTileSpecialLeftTarget k (by omega) j := by
  change (swap _ _)
    (radialTileSlotNextPerm k (by omega)
      (radialTileSpecialRightSlot k j hj)) = _
  rw [radialTileSpecialRight_next]
  exact swap_apply_left _ _

theorem radialTileSingleSwitchedPerm_left
    (k j : ℕ) (hj : j + 1 < k) :
    radialTileSingleSwitchedPerm k j hj
      (radialTileSpecialLeftSlot k j hj) =
      radialTileSpecialRightTarget k (by omega) j := by
  change (swap _ _)
    (radialTileSlotNextPerm k (by omega)
      (radialTileSpecialLeftSlot k j hj)) = _
  rw [radialTileSpecialLeft_next]
  exact swap_apply_right _ _

/-- At every other predecessor, the target swap leaves the old
successor unchanged. -/
theorem radialTileSingleSwitchedPerm_other
    (k j : ℕ) (hj : j + 1 < k)
    (slot : RadialTileSlot k)
    (hright : slot ≠ radialTileSpecialRightSlot k j hj)
    (hleft : slot ≠ radialTileSpecialLeftSlot k j hj) :
    radialTileSingleSwitchedPerm k j hj slot =
      radialTileSlotNextPerm k (by omega) slot := by
  have hrightTarget :
      radialTileSlotNextPerm k (by omega) slot ≠
        radialTileSpecialRightTarget k (by omega) j := by
    intro heq
    apply hright
    apply (radialTileSlotNextPerm k (by omega)).injective
    simpa [radialTileSpecialRight_next k j hj] using heq
  have hleftTarget :
      radialTileSlotNextPerm k (by omega) slot ≠
        radialTileSpecialLeftTarget k (by omega) j := by
    intro heq
    apply hleft
    apply (radialTileSlotNextPerm k (by omega)).injective
    simpa [radialTileSpecialLeft_next k j hj] using heq
  change (swap _ _)
    (radialTileSlotNextPerm k (by omega) slot) = _
  exact swap_apply_of_ne_of_ne hrightTarget hleftTarget

/-- In the physical edited graph, the north occurrence gives the
new successor step from the old right half to its swapped target. -/
theorem radialTileSwitched_right_north_edge
    (k j : ℕ) (hj : j + 1 < k) :
    (radialSquareBlueSwitchAt k j hj).source
        (radialBandSpecialNorthEdge k j hj) =
      radialTileSlotHalf (radialTileSpecialRightSlot k j hj) ∧
    (radialSquareBlueSwitchAt k j hj).target
        (radialBandSpecialNorthEdge k j hj) =
      radialTileSlotHalf
        (radialTileSingleSwitchedPerm k j hj
          (radialTileSpecialRightSlot k j hj)) := by
  rw [radialTileSingleSwitchedPerm_right]
  obtain ⟨hsource, htarget⟩ :=
    radialSquareBlueSwitchAt_north_endpoints k j hj
  exact ⟨hsource.trans (radialTileSpecialRight_half k j hj).symm,
    htarget.trans (radialTileSpecialLeftTarget_half k j hj).symm⟩

/-- In the physical edited graph, the south occurrence gives the
new successor step from the old left half to its swapped target,
traversed opposite to the chosen increasing-`u` edge orientation. -/
theorem radialTileSwitched_left_south_edge
    (k j : ℕ) (hj : j + 1 < k) :
    (radialSquareBlueSwitchAt k j hj).target
        (radialBandSpecialSouthEdge k j hj) =
      radialTileSlotHalf (radialTileSpecialLeftSlot k j hj) ∧
    (radialSquareBlueSwitchAt k j hj).source
        (radialBandSpecialSouthEdge k j hj) =
      radialTileSlotHalf
        (radialTileSingleSwitchedPerm k j hj
          (radialTileSpecialLeftSlot k j hj)) := by
  rw [radialTileSingleSwitchedPerm_left]
  obtain ⟨hsource, htarget⟩ :=
    radialSquareBlueSwitchAt_south_endpoints k j hj
  exact ⟨htarget.trans (radialTileSpecialLeft_half k j hj).symm,
    hsource.trans (radialTileSpecialRightTarget_half k j hj).symm⟩

/-- The checked abstract adjacent-swap theorem gives exactly one
cycle after the `k−1` physical target swaps. -/
theorem radialTileSwitchPrefix_orbitCount_one
    (k : ℕ) (hk : 0 < k) :
    orbitCount
      (radialBandSwitchPrefix
        (radialTileSlotNextPerm k hk)
        (radialTileSpecialRightTarget k hk)
        (radialTileSpecialLeftTarget k hk)
        (k - 1)) = 1 := by
  classical
  apply radialBandSwitchPrefix_one_orbit
    (initial := radialTileSlotNextPerm k hk)
    (label := fun slot : RadialTileSlot k => slot.1.val)
    (left := radialTileSpecialRightTarget k hk)
    (right := radialTileSpecialLeftTarget k hk)
    (steps := k - 1)
  · exact radialTileSlotNextPerm_preserves_band k hk
  · intro j hj
    exact radialTileSpecialRightTarget_band k hk j (by omega)
  · intro j hj
    exact radialTileSpecialLeftTarget_band k hk j (by omega)
  · rw [radialTileSlotNextPerm_orbitCount k hk]
    omega

end Undec.Core.Holant.Problem
