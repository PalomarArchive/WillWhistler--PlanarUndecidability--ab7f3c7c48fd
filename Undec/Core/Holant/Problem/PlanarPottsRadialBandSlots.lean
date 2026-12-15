module

public import Undec.Core.Holant.Problem.PlanarPottsRadialBandConnectivity

/-!
# Four equal-width slot rows in one radial band

One band's blue halves are enumerated by `Fin 4 × Fin k`:
left rail, right rail, descending middle, ascending middle. Slot zero
of the descending middle is the top boundary; slot zero of the
ascending middle is the bottom boundary. The remaining middle slots
are the two halves of split interior vertices.

This is the finite carrier for the explicit `4k` cycle order. Its
surjectivity follows from the checked six-family coverage theorem;
injectivity records the missing distinctness obligation.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- Four rows of `k` positions each. -/
abbrev RadialBandSlot (k : ℕ) := Fin 4 × Fin k

def radialBandSlotHalf (k j : ℕ) (hj : j < k)
    (slot : RadialBandSlot k) : RadialSquareHalf k :=
  if hleft : slot.1.val = 0 then
    radialBandLeft k j slot.2.val hj slot.2.isLt
  else if hright : slot.1.val = 1 then
    radialBandRight k j slot.2.val hj slot.2.isLt
  else if hdown : slot.1.val = 2 then
    if htop : slot.2.val = 0 then
      radialBandTop k j hj
    else
      radialBandMiddleSouthwest k j slot.2.val hj
        (by omega) slot.2.isLt
  else if hbottom : slot.2.val = 0 then
    radialBandBottom k j hj
  else
    radialBandMiddleNortheast k j slot.2.val hj
      (by omega) slot.2.isLt

theorem radialBandSlotHalf_label (k j : ℕ) (hj : j < k)
    (slot : RadialBandSlot k) :
    radialSquareHalfBand (radialBandSlotHalf k j hj slot) = j := by
  unfold radialBandSlotHalf
  split_ifs
  · exact radialBandLeft_label k j slot.2.val hj slot.2.isLt
  · exact radialBandRight_label k j slot.2.val hj slot.2.isLt
  · exact radialBandTop_label k j hj
  · exact radialBandMiddleSouthwest_label k j slot.2.val
      hj (by omega) slot.2.isLt
  · exact radialBandBottom_label k j hj
  · exact radialBandMiddleNortheast_label k j slot.2.val
      hj (by omega) slot.2.isLt

/-- Every half in a band occurs at one of its four rows. -/
theorem radialBandSlotHalf_surjective_on_fibre
    {k j : ℕ} (hj : j < k) (half : RadialSquareHalf k)
    (hband : radialSquareHalfBand half = j) :
    ∃ slot : RadialBandSlot k,
      radialBandSlotHalf k j hj slot = half := by
  rcases radialBand_fibre_covered hj half hband with
    htop | hbottom | ⟨t, ht, hleft⟩ |
    ⟨t, ht, hright⟩ | ⟨t, ht0, ht, hsw⟩ |
    ⟨t, ht0, ht, hne⟩
  · refine ⟨(2, ⟨0, by omega⟩), ?_⟩
    simpa [radialBandSlotHalf] using htop.symm
  · refine ⟨(3, ⟨0, by omega⟩), ?_⟩
    simpa [radialBandSlotHalf] using hbottom.symm
  · refine ⟨(0, ⟨t, ht⟩), ?_⟩
    simpa [radialBandSlotHalf] using hleft.symm
  · refine ⟨(1, ⟨t, ht⟩), ?_⟩
    simpa [radialBandSlotHalf] using hright.symm
  · refine ⟨(2, ⟨t, ht⟩), ?_⟩
    simpa [radialBandSlotHalf, Nat.ne_of_gt ht0] using hsw.symm
  · refine ⟨(3, ⟨t, ht⟩), ?_⟩
    simpa [radialBandSlotHalf, Nat.ne_of_gt ht0] using hne.symm

/-- The four slot rows have no repeated grid half. -/
theorem radialBandSlotHalf_injective
    (k j : ℕ) (hj : j < k) :
    Function.Injective (radialBandSlotHalf k j hj) := by
  intro first second heq
  rcases first with ⟨firstRow, firstPos⟩
  rcases second with ⟨secondRow, secondPos⟩
  have hu := congrArg (fun half : RadialSquareHalf k =>
    half.vertex.u) heq
  have hv := congrArg (fun half : RadialSquareHalf k =>
    half.vertex.v) heq
  have hp := congrArg (fun half : RadialSquareHalf k =>
    half.southwest) heq
  have hcodes : firstRow.val = secondRow.val ∧
      firstPos.val = secondPos.val := by
    by_cases hfirstZero : firstPos.val = 0 <;>
      by_cases hsecondZero : secondPos.val = 0 <;>
      fin_cases firstRow <;> fin_cases secondRow <;>
      simp [radialBandSlotHalf, radialBandLeft, radialBandRight,
        radialBandTop, radialBandBottom,
        radialBandMiddleSouthwest, radialBandMiddleNortheast,
        hfirstZero, hsecondZero] at hu hv hp ⊢
    all_goals omega
  exact Prod.ext (Fin.ext hcodes.1) (Fin.ext hcodes.2)

/-- An exact enumeration of all halves in a band. -/
noncomputable def radialBandSlotEquiv
    (k j : ℕ) (hj : j < k) :
    RadialBandSlot k ≃
      {half : RadialSquareHalf k // radialSquareHalfBand half = j} := by
  apply Equiv.ofBijective
    (fun slot => ⟨radialBandSlotHalf k j hj slot,
      radialBandSlotHalf_label k j hj slot⟩)
  constructor
  · intro first second heq
    exact radialBandSlotHalf_injective k j hj
      (congrArg Subtype.val heq)
  · intro ⟨half, hband⟩
    obtain ⟨slot, hslot⟩ :=
      radialBandSlotHalf_surjective_on_fibre hj half hband
    refine ⟨slot, ?_⟩
    exact Subtype.ext hslot

/-- Each of the `k` unswitched blue bands has exactly `4k` halves. -/
theorem radialBand_fibre_card
    (k j : ℕ) [Fintype (RadialSquareHalf k)] (hj : j < k) :
    Fintype.card
      {half : RadialSquareHalf k // radialSquareHalfBand half = j} =
      4 * k := by
  classical
  calc
    _ = Fintype.card (RadialBandSlot k) :=
      Fintype.card_congr (radialBandSlotEquiv k j hj).symm
    _ = 4 * k := by simp [RadialBandSlot]

end Undec.Core.Holant.Problem
