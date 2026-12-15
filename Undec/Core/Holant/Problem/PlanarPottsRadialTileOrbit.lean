module

public import Undec.Core.Holant.Problem.PlanarPottsRadialTileSlots
public import Undec.Core.Holant.Source.PermutationInvariantColouring

/-!
# Orbit count of the unswitched whole radial tile

The full successor acts independently on `k` bands, and the checked
single-band successor is transitive. Its cycle classes are therefore
equivalent to `Fin k`. This supplies the exact initial orbit count
for the adjacent-band transposition theorem without appealing to a
numerical probe.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Equiv Equiv.Perm
open Undec.Core.Holant.Source.Permutation

private theorem radialTileSlotPerm_pow_apply
    (k : ℕ) (hk : 0 < k) (band : Fin k)
    (slot : RadialBandSlot k) (power : ℕ) :
    (radialTileSlotNextPerm k hk ^ power) (band, slot) =
      (band, (radialBandSlotNextPerm k hk ^ power) slot) := by
  induction power with
  | zero => rfl
  | succ power ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih,
        pow_succ', Equiv.Perm.mul_apply]
      rfl

private theorem radialTileSlotPerm_lift_sameCycle
    (k : ℕ) (hk : 0 < k) (band : Fin k)
    (first second : RadialBandSlot k)
    (hsame : (radialBandSlotNextPerm k hk).SameCycle
      first second) :
    (radialTileSlotNextPerm k hk).SameCycle
      (band, first) (band, second) := by
  obtain ⟨power, hpower⟩ := hsame.exists_nat_pow_eq
  refine ⟨(power : ℤ), ?_⟩
  rw [zpow_natCast, radialTileSlotPerm_pow_apply, hpower]

/-- Whole-tile successor cycles are exactly the band fibres. -/
theorem radialTileSlotNextPerm_sameCycle_iff_band_eq
    (k : ℕ) (hk : 0 < k)
    (first second : RadialTileSlot k) :
    (radialTileSlotNextPerm k hk).SameCycle first second ↔
      first.1 = second.1 := by
  constructor
  · intro hsame
    exact colouring_eq_of_sameCycle
      (radialTileSlotNextPerm k hk)
      (fun slot : RadialTileSlot k => slot.1)
      (by intro slot; rfl) hsame
  · intro hband
    rcases first with ⟨firstBand, firstSlot⟩
    rcases second with ⟨secondBand, secondSlot⟩
    change firstBand = secondBand at hband
    subst secondBand
    have hfirst := radialBandSlotNextPerm_sameCycle_top
      k hk firstSlot
    have hsecond := radialBandSlotNextPerm_sameCycle_top
      k hk secondSlot
    change (radialBandSlotNextPerm k hk).SameCycle
      ((2, ⟨0, hk⟩) : RadialBandSlot k) firstSlot at hfirst
    change (radialBandSlotNextPerm k hk).SameCycle
      ((2, ⟨0, hk⟩) : RadialBandSlot k) secondSlot at hsecond
    exact radialTileSlotPerm_lift_sameCycle k hk firstBand
      firstSlot secondSlot (hfirst.symm.trans hsecond)

/-- An orbit is represented by its unique band index. -/
noncomputable def radialTileSlotOrbitEquiv
    (k : ℕ) (hk : 0 < k) :
    OrbitQuotient (radialTileSlotNextPerm k hk) ≃ Fin k where
  toFun := Quotient.lift (fun slot : RadialTileSlot k => slot.1)
    (by
      intro first second hsame
      exact (radialTileSlotNextPerm_sameCycle_iff_band_eq
        k hk first second).mp hsame)
  invFun := fun band =>
    ⟦(band, ((2, ⟨0, hk⟩) : RadialBandSlot k))⟧
  left_inv := by
    intro orbit
    refine Quotient.inductionOn orbit ?_
    intro slot
    apply Quotient.sound
    exact (radialTileSlotNextPerm_sameCycle_iff_band_eq
      k hk _ _).mpr rfl
  right_inv := by intro band; rfl

/-- The unswitched tile has exactly `k` successor cycles. -/
theorem radialTileSlotNextPerm_orbitCount
    (k : ℕ) (hk : 0 < k) :
    orbitCount (radialTileSlotNextPerm k hk) = k := by
  classical
  rw [← card_orbitQuotient, Nat.card_eq_fintype_card]
  simpa using Fintype.card_congr (radialTileSlotOrbitEquiv k hk)

end Undec.Core.Holant.Problem
