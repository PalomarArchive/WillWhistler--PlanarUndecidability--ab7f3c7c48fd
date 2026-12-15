module

public import Undec.Core.Holant.Problem.PlanarPottsRadialBandSuccessorOrbit
public import Undec.Core.Holant.Problem.PlanarPottsRadialBandSwitch

/-!
# All unswitched radial bands on one carrier

The product `Fin k × (Fin 4 × Fin k)` names every blue grid half:
the first coordinate is its band, and the latter two name its
position in the band's explicit 4k-cycle. The initial successor
advances within one band. This carrier makes the later target swaps
and their band labels independent of a numbered plane-map writer.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

abbrev RadialTileSlot (k : ℕ) := Fin k × RadialBandSlot k

def radialTileSlotHalf {k : ℕ} (slot : RadialTileSlot k) :
    RadialSquareHalf k :=
  radialBandSlotHalf k slot.1.val slot.1.isLt slot.2

theorem radialTileSlotHalf_label {k : ℕ} (slot : RadialTileSlot k) :
    radialSquareHalfBand (radialTileSlotHalf slot) = slot.1.val :=
  radialBandSlotHalf_label k slot.1.val slot.1.isLt slot.2

/-- Every variable-width blue half has a unique band and slot row. -/
theorem radialTileSlotHalf_bijective (k : ℕ) (hk : 0 < k) :
    Function.Bijective
      (radialTileSlotHalf : RadialTileSlot k → RadialSquareHalf k) := by
  constructor
  · rintro ⟨firstBand, firstSlot⟩ ⟨secondBand, secondSlot⟩ heq
    have hlabel := congrArg radialSquareHalfBand heq
    rw [radialTileSlotHalf_label, radialTileSlotHalf_label] at hlabel
    have hband : firstBand = secondBand := Fin.ext hlabel
    subst secondBand
    have hslot := radialBandSlotHalf_injective k firstBand.val
      firstBand.isLt heq
    exact Prod.ext rfl hslot
  · intro half
    have hlt : radialSquareHalfBand half < k :=
      radialSquareBand_lt k half.vertex.u half.southwest
        hk
    let band : Fin k := ⟨radialSquareHalfBand half, hlt⟩
    obtain ⟨slot, hslot⟩ :=
      radialBandSlotHalf_surjective_on_fibre band.isLt half rfl
    exact ⟨(band, slot), hslot⟩

/-- The encoding equivalence is used for graph/permutation
comparisons; it contains no solver or cost assumption. -/
noncomputable def radialTileSlotEquiv (k : ℕ) (hk : 0 < k) :
    RadialTileSlot k ≃ RadialSquareHalf k :=
  Equiv.ofBijective radialTileSlotHalf
    (radialTileSlotHalf_bijective k hk)

/-- The unswitched blue successor advances only within its band. -/
def radialTileSlotNextPerm (k : ℕ) (hk : 0 < k) :
    Equiv.Perm (RadialTileSlot k) where
  toFun := fun slot => (slot.1, radialBandSlotNext k hk slot.2)
  invFun := fun slot => (slot.1, radialBandSlotPrev k hk slot.2)
  left_inv := by
    intro slot
    exact Prod.ext rfl ((radialBandSlotPrev_next k hk) slot.2)
  right_inv := by
    intro slot
    exact Prod.ext rfl
      ((radialBandSlotNextPerm k hk).right_inv slot.2)

@[simp] theorem radialTileSlotNextPerm_apply
    (k : ℕ) (hk : 0 < k) (slot : RadialTileSlot k) :
    radialTileSlotNextPerm k hk slot =
      (slot.1, radialBandSlotNext k hk slot.2) := rfl

theorem radialTileSlotNextPerm_preserves_band
    (k : ℕ) (hk : 0 < k) (slot : RadialTileSlot k) :
    (radialTileSlotNextPerm k hk slot).1.val = slot.1.val := rfl

end Undec.Core.Holant.Problem
