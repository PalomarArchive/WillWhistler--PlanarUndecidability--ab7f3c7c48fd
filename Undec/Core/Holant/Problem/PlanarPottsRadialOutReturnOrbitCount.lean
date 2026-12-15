module

public import Undec.Core.Holant.Problem.PlanarPottsRadialOutReturnCycles
public import Undec.Core.Holant.Source.PermutationOrbitLabel
public import Undec.Core.Holant.Source.PermutationInvariantColouring

/-!
# Outgoing radial return orbit labels

Each outgoing blue-return orbit has one row-two slot. The label of
the orbit is the band and position of that slot. The boundary clauses
account for the seam cycle, which crosses into a neighbouring band.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source.Permutation

/-- The row-two marker of the outgoing return cycle containing a slot. -/
def radialTileOutReturnLabel
    (k : ℕ) (hk : 0 < k)
    (slot : RadialTileSlot k) : Fin k × Fin k :=
  let band := slot.1
  let row := slot.2.1
  let position := slot.2.2
  if row = 0 then
    if position.val + 1 < k then (band, position)
    else if band.val = 0 then (band, position)
    else (⟨band.val - 1, by omega⟩, position)
  else if row = 1 then
    if position.val + 1 < k then (band, position)
    else if h : band.val + 1 < k then
      (⟨band.val + 1, h⟩, position)
    else (band, position)
  else if row = 2 then (band, position)
  else if position.val = 0 then
    (band, ⟨k - 1, by omega⟩)
  else (band, ⟨position.val - 1, by omega⟩)

@[simp] theorem radialTileOutReturnLabel_rowTwo
    (k : ℕ) (hk : 0 < k) (band position : Fin k) :
    radialTileOutReturnLabel k hk (band, (2, position)) =
      (band, position) := by
  simp [radialTileOutReturnLabel]

/-- The label is constant along the outgoing first return. -/
theorem radialTileOutReturnLabel_invariant
    (k : ℕ) (hk : 0 < k)
    (slot : RadialTileSlot k) :
    radialTileOutReturnLabel k hk
        (radialTileOutBlueReturnSlot k hk slot) =
      radialTileOutReturnLabel k hk slot := by
  obtain ⟨band, row, position⟩ := slot
  fin_cases row
  · change radialTileOutReturnLabel k hk
        (radialTileOutBlueReturnSlot k hk (band, (0, position))) =
          radialTileOutReturnLabel k hk (band, (0, position))
    by_cases hposition : position.val + 1 < k
    ·
      rw [radialTileOutReturn_rowZero_regular k hk band position hposition]
      simp [radialTileOutReturnLabel, hposition]
    · by_cases hband : band.val = 0
      · have hbandEq : band = ⟨0, hk⟩ := Fin.ext hband
        subst band
        have hpositionEq : position = ⟨k - 1, by omega⟩ :=
          Fin.ext (by change position.val = k - 1; have := position.isLt; omega)
        rw [hpositionEq]
        rw [radialTileOutReturn_rowZero_last_firstBand]
        simp [radialTileOutReturnLabel]
      · have hpositive : 0 < band.val := by omega
        have hpositionEq : position = ⟨k - 1, by omega⟩ :=
          Fin.ext (by change position.val = k - 1; have := position.isLt; omega)
        rw [hpositionEq]
        rw [radialTileOutReturn_rowZero_last_laterBand k hk band hpositive]
        simp [radialTileOutReturnLabel, hband]
        omega
  · change radialTileOutReturnLabel k hk
        (radialTileOutBlueReturnSlot k hk (band, (1, position))) =
          radialTileOutReturnLabel k hk (band, (1, position))
    by_cases hposition : position.val + 1 < k
    · rw [radialTileOutReturn_rowOne_regular k hk band position hposition]
      simp [radialTileOutReturnLabel, hposition]
    · have hpositionEq : position = ⟨k - 1, by omega⟩ :=
        Fin.ext (by change position.val = k - 1; have := position.isLt; omega)
      rw [hpositionEq]
      by_cases hband : band.val + 1 < k
      · rw [radialTileOutReturn_rowOne_last_nonfinalBand k hk band hband]
        simp [radialTileOutReturnLabel, hband]
        omega
      · have hlast : band.val = k - 1 := by
          have := band.isLt
          omega
        rw [radialTileOutReturn_rowOne_last_finalBand k hk band hlast]
        simp [radialTileOutReturnLabel, hband]
  · change radialTileOutReturnLabel k hk
        (radialTileOutBlueReturnSlot k hk (band, (2, position))) =
          radialTileOutReturnLabel k hk (band, (2, position))
    by_cases hposition : position.val + 1 < k
    · rw [radialTileOutReturn_rowTwo_regular k hk band position hposition]
      simp [radialTileOutReturnLabel, hposition]
    · have hpositionEq : position = ⟨k - 1, by omega⟩ :=
        Fin.ext (by change position.val = k - 1; have := position.isLt; omega)
      rw [hpositionEq]
      by_cases hband : band.val = 0
      · have hbandEq : band = ⟨0, hk⟩ := Fin.ext hband
        subst band
        rw [radialTileOutReturn_rowTwo_last_firstBand]
        simp [radialTileOutReturnLabel]
      · have hpositive : 0 < band.val := by omega
        rw [radialTileOutReturn_rowTwo_last_laterBand k hk band hpositive]
        have hlast : ¬ k - 1 + 1 < k := by omega
        have hnext : band.val - 1 + 1 < k := by
          have := band.isLt
          omega
        simp [radialTileOutReturnLabel, hlast, hnext]
        apply Fin.ext
        simp
        omega
  · change radialTileOutReturnLabel k hk
        (radialTileOutBlueReturnSlot k hk (band, (3, position))) =
          radialTileOutReturnLabel k hk (band, (3, position))
    by_cases hzero : position.val = 0
    · have hpositionEq : position = ⟨0, hk⟩ := Fin.ext hzero
      rw [hpositionEq]
      by_cases hband : band.val + 1 < k
      · rw [radialTileOutReturn_rowThree_zero_nonfinalBand k hk band hband]
        simp [radialTileOutReturnLabel]
        omega
      · have hlast : band.val = k - 1 := by
          have := band.isLt
          omega
        rw [radialTileOutReturn_rowThree_zero_finalBand k hk band hlast]
        simp [radialTileOutReturnLabel, hband]
    · have hpositive : 0 < position.val := by omega
      let b : Fin (k - 1) := ⟨position.val - 1, by omega⟩
      have hpositionEq :
          (⟨b.val + 1, by have := b.isLt; omega⟩ : Fin k) =
            position := by
        apply Fin.ext
        dsimp [b]
        omega
      rw [← hpositionEq,
        radialTileOutReturn_rowThree_regular k hk band b]
      simp [radialTileOutReturnLabel, b]
      omega

private theorem sameCycle_of_apply_eq
    {α : Type*} (permutation : Equiv.Perm α)
    {source target : α} (h : permutation source = target) :
    permutation.SameCycle source target := by
  rw [← h]
  exact (Equiv.Perm.sameCycle_apply_right).2
    (Equiv.Perm.SameCycle.refl permutation source)

/-- The seam row-three slot is reached from its own band's row-two
marker in two returns, including the first-band boundary case. -/
private theorem radialTileOutReturn_rowThree_zero_reachable
    (k : ℕ) (hk : 0 < k) (band : Fin k) :
    (radialTileOutBlueReturnSlot k hk).SameCycle
      (band, (2, ⟨k - 1, by omega⟩))
      (band, (3, ⟨0, hk⟩)) := by
  let permutation := radialTileOutBlueReturnSlot k hk
  by_cases hfirst : band.val = 0
  · have hband : band = ⟨0, hk⟩ := Fin.ext hfirst
    subst band
    have hstep1 := sameCycle_of_apply_eq permutation
      (radialTileOutReturn_rowTwo_last_firstBand k hk)
    have hstep2 := sameCycle_of_apply_eq permutation
      (radialTileOutReturn_rowZero_last_firstBand k hk)
    exact hstep1.trans hstep2
  · have hpositive : 0 < band.val := by omega
    let previous : Fin k := ⟨band.val - 1, by omega⟩
    have hprevious : previous.val + 1 < k := by
      dsimp [previous]
      have := band.isLt
      omega
    have hband :
        (⟨previous.val + 1, hprevious⟩ : Fin k) = band := by
      apply Fin.ext
      dsimp [previous]
      omega
    have hstep1 : permutation.SameCycle
        (band, (2, ⟨k - 1, by omega⟩))
        (previous, (1, ⟨k - 1, by omega⟩)) := by
      apply sameCycle_of_apply_eq
      simpa only [previous] using
        radialTileOutReturn_rowTwo_last_laterBand k hk band hpositive
    have hstep2 : permutation.SameCycle
        (previous, (1, ⟨k - 1, by omega⟩))
        (band, (3, ⟨0, hk⟩)) := by
      apply sameCycle_of_apply_eq
      simpa only [hband] using
        radialTileOutReturn_rowOne_last_nonfinalBand k hk previous hprevious
    exact hstep1.trans hstep2

private theorem radialTileOutReturn_rowThree_positive_reachable
    (k : ℕ) (hk : 0 < k) (band : Fin k)
    (position : Fin (k - 1)) :
    (radialTileOutBlueReturnSlot k hk).SameCycle
      (band, (2, ⟨position.val, by have := position.isLt; omega⟩))
      (band, (3, ⟨position.val + 1,
        by have := position.isLt; omega⟩)) := by
  let permutation := radialTileOutBlueReturnSlot k hk
  let slotPosition : Fin k :=
    ⟨position.val, by have := position.isLt; omega⟩
  have hregular : slotPosition.val + 1 < k := by
    dsimp [slotPosition]
    have := position.isLt
    omega
  have hstep1 := sameCycle_of_apply_eq permutation
    (radialTileOutReturn_rowTwo_regular k hk band
      slotPosition hregular)
  have hstep2 := sameCycle_of_apply_eq permutation
    (radialTileOutReturn_rowZero_regular k hk band
      slotPosition hregular)
  exact hstep1.trans hstep2

private theorem radialTileOutReturn_rowOne_regular_reachable
    (k : ℕ) (hk : 0 < k) (band : Fin k)
    (position : Fin (k - 1)) :
    (radialTileOutBlueReturnSlot k hk).SameCycle
      (band, (2, ⟨position.val, by have := position.isLt; omega⟩))
      (band, (1, ⟨position.val, by have := position.isLt; omega⟩)) := by
  let permutation := radialTileOutBlueReturnSlot k hk
  have hstep1 := radialTileOutReturn_rowThree_positive_reachable
    k hk band position
  have hstep2 := sameCycle_of_apply_eq permutation
    (radialTileOutReturn_rowThree_regular k hk band position)
  exact hstep1.trans hstep2

/-- Every outgoing return orbit contains a row-two marker. -/
theorem radialTileOutReturn_rowTwo_reachable
    (k : ℕ) (hk : 0 < k) (slot : RadialTileSlot k) :
    ∃ marker : Fin k × Fin k,
      (radialTileOutBlueReturnSlot k hk).SameCycle
        (marker.1, (2, marker.2)) slot := by
  let permutation := radialTileOutBlueReturnSlot k hk
  obtain ⟨band, row, position⟩ := slot
  fin_cases row
  · change ∃ marker : Fin k × Fin k,
        permutation.SameCycle (marker.1, (2, marker.2))
          (band, (0, position))
    by_cases hregular : position.val + 1 < k
    · refine ⟨(band, position), ?_⟩
      exact sameCycle_of_apply_eq permutation
        (radialTileOutReturn_rowTwo_regular k hk band position hregular)
    · have hposition : position = ⟨k - 1, by omega⟩ :=
        Fin.ext (by change position.val = k - 1; have := position.isLt; omega)
      rw [hposition]
      by_cases hfirst : band.val = 0
      · have hband : band = ⟨0, hk⟩ := Fin.ext hfirst
        subst band
        refine ⟨(⟨0, hk⟩, ⟨k - 1, by omega⟩), ?_⟩
        exact sameCycle_of_apply_eq permutation
          (radialTileOutReturn_rowTwo_last_firstBand k hk)
      · have hpositive : 0 < band.val := by omega
        let previous : Fin k := ⟨band.val - 1, by omega⟩
        have hprevious : previous.val + 1 < k := by
          dsimp [previous]
          have := band.isLt
          omega
        have hband :
            (⟨previous.val + 1, hprevious⟩ : Fin k) = band := by
          apply Fin.ext
          dsimp [previous]
          omega
        refine ⟨(previous, ⟨k - 1, by omega⟩), ?_⟩
        have hstep1 := radialTileOutReturn_rowThree_zero_reachable
          k hk previous
        have hstep2 : permutation.SameCycle
            (previous, (3, ⟨0, hk⟩))
            (band, (0, ⟨k - 1, by omega⟩)) := by
          apply sameCycle_of_apply_eq
          simpa only [hband] using
            radialTileOutReturn_rowThree_zero_nonfinalBand
              k hk previous hprevious
        exact hstep1.trans hstep2
  · change ∃ marker : Fin k × Fin k,
        permutation.SameCycle (marker.1, (2, marker.2))
          (band, (1, position))
    by_cases hregular : position.val + 1 < k
    · let b : Fin (k - 1) := ⟨position.val, by omega⟩
      have hposition :
          (⟨b.val, by have := b.isLt; omega⟩ : Fin k) =
            position := by
        apply Fin.ext
        rfl
      rw [← hposition]
      exact ⟨(band, ⟨b.val, by have := b.isLt; omega⟩),
        radialTileOutReturn_rowOne_regular_reachable k hk band b⟩
    · have hposition : position = ⟨k - 1, by omega⟩ :=
        Fin.ext (by change position.val = k - 1; have := position.isLt; omega)
      rw [hposition]
      by_cases hnonfinal : band.val + 1 < k
      · let next : Fin k := ⟨band.val + 1, hnonfinal⟩
        have hnext : 0 < next.val := by dsimp [next]; omega
        have hband :
            (⟨next.val - 1, by omega⟩ : Fin k) = band := by
          apply Fin.ext
          change band.val + 1 - 1 = band.val
          omega
        refine ⟨(next, ⟨k - 1, by omega⟩), ?_⟩
        apply sameCycle_of_apply_eq
        simpa only [hband] using
          radialTileOutReturn_rowTwo_last_laterBand k hk next hnext
      · have hfinal : band.val = k - 1 := by
          have := band.isLt
          omega
        refine ⟨(band, ⟨k - 1, by omega⟩), ?_⟩
        have hstep1 := radialTileOutReturn_rowThree_zero_reachable
          k hk band
        have hstep2 := sameCycle_of_apply_eq permutation
          (radialTileOutReturn_rowThree_zero_finalBand
            k hk band hfinal)
        exact hstep1.trans hstep2
  · change ∃ marker : Fin k × Fin k,
        permutation.SameCycle (marker.1, (2, marker.2))
          (band, (2, position))
    exact ⟨(band, position),
      Equiv.Perm.SameCycle.refl permutation _⟩
  · change ∃ marker : Fin k × Fin k,
        permutation.SameCycle (marker.1, (2, marker.2))
          (band, (3, position))
    by_cases hzero : position.val = 0
    · have hposition : position = ⟨0, hk⟩ := Fin.ext hzero
      rw [hposition]
      exact ⟨(band, ⟨k - 1, by omega⟩),
        radialTileOutReturn_rowThree_zero_reachable k hk band⟩
    · have hpositive : 0 < position.val := by omega
      let b : Fin (k - 1) := ⟨position.val - 1, by omega⟩
      have hposition :
          (⟨b.val + 1, by have := b.isLt; omega⟩ : Fin k) =
            position := by
        apply Fin.ext
        dsimp [b]
        omega
      rw [← hposition]
      exact ⟨(band, ⟨b.val, by have := b.isLt; omega⟩),
        radialTileOutReturn_rowThree_positive_reachable k hk band b⟩

/-- The row-two label is a complete invariant of outgoing return
orbits. -/
theorem radialTileOutReturnLabel_complete
    (k : ℕ) (hk : 0 < k)
    (first second : RadialTileSlot k) :
    (radialTileOutBlueReturnSlot k hk).SameCycle first second ↔
      radialTileOutReturnLabel k hk first =
        radialTileOutReturnLabel k hk second := by
  let permutation := radialTileOutBlueReturnSlot k hk
  let label := radialTileOutReturnLabel k hk
  have hinvariant : ∀ slot, label (permutation slot) = label slot :=
    radialTileOutReturnLabel_invariant k hk
  constructor
  · intro hsame
    exact colouring_eq_of_sameCycle permutation label hinvariant hsame
  · intro hequal
    obtain ⟨firstMarker, hfirst⟩ :=
      radialTileOutReturn_rowTwo_reachable k hk first
    obtain ⟨secondMarker, hsecond⟩ :=
      radialTileOutReturn_rowTwo_reachable k hk second
    have hfirstLabel : firstMarker = label first := by
      simpa [label] using
        colouring_eq_of_sameCycle permutation label
          hinvariant hfirst
    have hsecondLabel : secondMarker = label second := by
      simpa [label] using
        colouring_eq_of_sameCycle permutation label
          hinvariant hsecond
    have hmarkers : firstMarker = secondMarker := by
      calc
        firstMarker = label first := hfirstLabel
        _ = label second := hequal
        _ = secondMarker := hsecondLabel.symm
    rw [hmarkers] at hfirst
    exact hfirst.symm.trans hsecond

/-- The outgoing blue first-return permutation has exactly one
orbit for each of the `k²` row-two slots. -/
theorem radialTileOutBlueReturnSlot_orbitCount
    (k : ℕ) (hk : 0 < k) :
    orbitCount (radialTileOutBlueReturnSlot k hk) = k * k := by
  have hcount := orbitCount_eq_natCard_label
    (radialTileOutBlueReturnSlot k hk)
    (radialTileOutReturnLabel k hk)
    (radialTileOutReturnLabel_complete k hk)
    (fun marker => ⟨(marker.1, (2, marker.2)), by
      exact radialTileOutReturnLabel_rowTwo
        k hk marker.1 marker.2⟩)
  simpa using hcount

/-- The outgoing part of the full radial tile has `k²` face orbits. -/
theorem radialTileOutBlueReturn_orbitCount
    (k : ℕ) (hk : 0 < k) :
    orbitCount (radialTileOutBlueReturn k hk) = k * k := by
  let equivalence := radialTileVertexLabelEquiv k hk
  have hintertwines (label : RadialTileVertexLabel k) :
      equivalence (radialTileOutBlueReturn k hk label) =
        radialTileOutBlueReturnSlot k hk (equivalence label) := by
    simp [equivalence, radialTileOutBlueReturnSlot]
  exact (orbitCount_conj_equiv equivalence hintertwines).trans
    (radialTileOutBlueReturnSlot_orbitCount k hk)

end Undec.Core.Holant.Problem
