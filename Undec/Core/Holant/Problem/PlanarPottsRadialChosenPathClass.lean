module

public import Undec.Core.Holant.Problem.PlanarPottsRadialChosenBlueMatching
public import Undec.Core.Holant.Problem.PlanarPottsRadialFinalSuccessorTable

/-!
# Diagonal classes for the two selected radial phases

Each selected blue edge and each red split edge stays within one
numeric diagonal class. The boundary labels of a class are the two
ports prescribed by the vertical or horizontal tile phase. These
invariants are a first step toward proving that every class is one
physical path; they do not assert connectivity of a class.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- Numeric diagonal preserved by the vertical selected edges. -/
def radialTileVerticalClass {k : ℕ} (slot : RadialTileSlot k) : ℕ :=
  let band := slot.1.val
  let row := slot.2.1.val
  let position := slot.2.2.val
  if row = 0 then k + band - (position + 1)
  else if row = 3 ∧ position = 0 then band
  else k + band - position

/-- Numeric diagonal preserved by the horizontal selected edges. -/
def radialTileHorizontalClass {k : ℕ} (slot : RadialTileSlot k) : ℕ :=
  let band := slot.1.val
  let row := slot.2.1.val
  let position := slot.2.2.val
  if row = 1 then band + position + 1
  else if row = 3 ∧ position = 0 then band + k
  else band + position

def radialTileChosenPathClass {k : ℕ} (vertical : Bool)
    (slot : RadialTileSlot k) : ℕ :=
  if vertical then radialTileVerticalClass slot
  else radialTileHorizontalClass slot

theorem radialTileVerticalClass_redSite
    {k : ℕ} (site : RadialRedSite k) :
    radialTileVerticalClass (radialRedSiteNortheastSlot site) =
      radialTileVerticalClass (radialRedSiteSouthwestSlot site) := by
  rcases site with ⟨a, b⟩ | ⟨a, b⟩
  · simp [radialTileVerticalClass, radialRedSiteNortheastSlot,
      radialRedSiteSouthwestSlot]
    omega
  · simp [radialTileVerticalClass, radialRedSiteNortheastSlot,
      radialRedSiteSouthwestSlot]

theorem radialTileHorizontalClass_redSite
    {k : ℕ} (site : RadialRedSite k) :
    radialTileHorizontalClass (radialRedSiteNortheastSlot site) =
      radialTileHorizontalClass (radialRedSiteSouthwestSlot site) := by
  rcases site with ⟨a, b⟩ | ⟨a, b⟩
  · simp [radialTileHorizontalClass, radialRedSiteNortheastSlot,
      radialRedSiteSouthwestSlot]
    omega
  · simp [radialTileHorizontalClass, radialRedSiteNortheastSlot,
      radialRedSiteSouthwestSlot]

theorem radialTileChosenPathClass_redSite
    {k : ℕ} (vertical : Bool) (site : RadialRedSite k) :
    radialTileChosenPathClass vertical (radialRedSiteNortheastSlot site) =
      radialTileChosenPathClass vertical (radialRedSiteSouthwestSlot site) := by
  cases vertical
  · exact radialTileHorizontalClass_redSite site
  · exact radialTileVerticalClass_redSite site

/-- The two boundary ports expected in each diagonal class receive
the same number. Sides are ordered `hr`, `rt`, `tl`, `lh`. -/
def radialTilePortPathClass (k : ℕ) (vertical : Bool)
    (port : RadialBoundaryPort k) : ℕ :=
  if vertical then
    if port.1.val = 0 ∨ port.1.val = 1 then
      k + port.2.val
    else k - port.2.val - 1
  else if port.1.val = 1 ∨ port.1.val = 2 then
    port.2.val
  else 2 * k - port.2.val - 1

theorem radialTileChosenPathClass_boundary
    (k : ℕ) (hk : 0 < k) (vertical : Bool)
    (port : RadialBoundaryPort k) :
    radialTileChosenPathClass vertical
      (radialBoundaryPortSlot hk port) =
      radialTilePortPathClass k vertical port := by
  rcases port with ⟨side, index⟩
  cases vertical <;> fin_cases side <;>
    simp [radialTileChosenPathClass, radialTilePortPathClass,
      radialBoundaryPortSlot, radialTileVerticalClass,
      radialTileHorizontalClass] <;> omega

theorem radialTileRedSlotPairing_northeast
    (k : ℕ) (hk : 0 < k) (site : RadialRedSite k) :
    radialTileRedSlotPairing k hk
      (radialRedSiteNortheastSlot site) =
      radialRedSiteSouthwestSlot site := by
  have hnortheast :
      radialRedSiteNortheastSlot site =
        radialTileVertexLabelEquiv k hk (.inr (site, false)) := rfl
  have hsouthwest :
      radialRedSiteSouthwestSlot site =
        radialTileVertexLabelEquiv k hk (.inr (site, true)) := rfl
  rw [hnortheast, hsouthwest]
  simp only [radialTileRedSlotPairing, Equiv.trans_apply,
    Equiv.symm_apply_apply]
  rfl

theorem radialTileRedSlotPairing_southwest
    (k : ℕ) (hk : 0 < k) (site : RadialRedSite k) :
    radialTileRedSlotPairing k hk
      (radialRedSiteSouthwestSlot site) =
      radialRedSiteNortheastSlot site := by
  have hnortheast :
      radialRedSiteNortheastSlot site =
        radialTileVertexLabelEquiv k hk (.inr (site, false)) := rfl
  have hsouthwest :
      radialRedSiteSouthwestSlot site =
        radialTileVertexLabelEquiv k hk (.inr (site, true)) := rfl
  rw [hnortheast, hsouthwest]
  simp only [radialTileRedSlotPairing, Equiv.trans_apply,
    Equiv.symm_apply_apply]
  rfl

/-- The red physical matching cannot change a diagonal class. -/
theorem radialTileChosenPathClass_redPairing
    (k : ℕ) (hk : 0 < k) (vertical : Bool)
    (slot : RadialTileSlot k) :
    radialTileChosenPathClass vertical
      (radialTileRedSlotPairing k hk slot) =
      radialTileChosenPathClass vertical slot := by
  obtain ⟨label, rfl⟩ :=
    (radialTileVertexLabelEquiv k hk).surjective slot
  rcases label with port | ⟨site, side⟩
  · rw [← show radialBoundaryPortSlot hk port =
        radialTileVertexLabelEquiv k hk (.inl port) from rfl]
    rw [radialTileRedSlotPairing_boundary]
  · cases side
    · rw [← show radialRedSiteNortheastSlot site =
          radialTileVertexLabelEquiv k hk
            (.inr (site, false)) from rfl]
      rw [radialTileRedSlotPairing_northeast]
      exact (radialTileChosenPathClass_redSite vertical site).symm
    · rw [← show radialRedSiteSouthwestSlot site =
          radialTileVertexLabelEquiv k hk
            (.inr (site, true)) from rfl]
      rw [radialTileRedSlotPairing_southwest]
      exact radialTileChosenPathClass_redSite vertical site

private theorem radialTileHorizontalClass_final_rowTwo
    (k : ℕ) (hk : 0 < k) (band position : Fin k) :
    radialTileHorizontalClass
      (radialTileFinalPerm k hk (band, (2, position))) =
      radialTileHorizontalClass (band, (2, position)) := by
  rw [radialTileFinalPerm_rowTwo]
  simp [radialTileHorizontalClass]

private theorem radialTileHorizontalClass_final_rowThree
    (k : ℕ) (hk : 0 < k) (band position : Fin k) :
    radialTileHorizontalClass
      (radialTileFinalPerm k hk (band, (3, position))) =
      radialTileHorizontalClass (band, (3, position)) := by
  by_cases hzero : position.val = 0
  · have hposition : position = ⟨0, hk⟩ := Fin.ext hzero
    rw [hposition]
    rw [radialTileFinalPerm_rowThree_zero]
    simp [radialTileHorizontalClass]
    omega
  · have hpositive : 0 < position.val := by omega
    rw [radialTileFinalPerm_rowThree_positive k hk band position hpositive]
    simp [radialTileHorizontalClass, hzero]
    omega

private theorem radialTileHorizontalClass_final_lower
    (k : ℕ) (hk : 0 < k) (slot : RadialTileSlot k)
    (hlower : radialTileBlueVertical slot = false) :
    radialTileHorizontalClass (radialTileFinalPerm k hk slot) =
      radialTileHorizontalClass slot := by
  rcases slot with ⟨band, row, position⟩
  fin_cases row
  · simp [radialTileBlueVertical] at hlower
  · simp [radialTileBlueVertical] at hlower
  · exact radialTileHorizontalClass_final_rowTwo k hk band position
  · exact radialTileHorizontalClass_final_rowThree k hk band position

theorem radialTileHorizontalClass_chosenBlue
    (k : ℕ) (hk : 0 < k) (slot : RadialTileSlot k) :
    radialTileHorizontalClass
      (radialTileChosenBlueMate k hk false slot) =
      radialTileHorizontalClass slot := by
  by_cases hselected : radialTileBlueVertical slot = false
  · simp only [radialTileChosenBlueMate, ite_eq_left hselected]
    exact radialTileHorizontalClass_final_lower k hk slot hselected
  · let prior := (radialTileFinalPerm k hk).symm slot
    have hprior : radialTileBlueVertical prior = false := by
      have hflip := radialTileBlueVertical_final_flip k hk prior
      rw [(radialTileFinalPerm k hk).apply_symm_apply] at hflip
      cases hcolor : radialTileBlueVertical slot <;> simp_all
    have hclass := radialTileHorizontalClass_final_lower
      k hk prior hprior
    rw [(radialTileFinalPerm k hk).apply_symm_apply] at hclass
    simpa only [radialTileChosenBlueMate, ite_eq_right hselected] using hclass.symm

private theorem radialTileVerticalClass_final_rowZero
    (k : ℕ) (hk : 0 < k) (band position : Fin k) :
    radialTileVerticalClass
      (radialTileFinalPerm k hk (band, (0, position))) =
      radialTileVerticalClass (band, (0, position)) := by
  by_cases hregular : position.val + 1 < k
  · rw [radialTileFinalPerm_rowZero_regular k hk band position hregular]
    simp [radialTileVerticalClass]
  · have hlast : position.val = k - 1 := by
      have := position.isLt
      omega
    have hposition : position = ⟨k - 1, by omega⟩ := Fin.ext hlast
    rw [hposition]
    by_cases hband : band.val = 0
    · have hfirst : band = ⟨0, hk⟩ := Fin.ext hband
      rw [hfirst]
      rw [radialTileFinalPerm_rowZero_last_firstBand]
      simp [radialTileVerticalClass]
      omega
    · have hpositive : 0 < band.val := by omega
      rw [radialTileFinalPerm_rowZero_last_laterBand
        k hk band hpositive]
      have hj : band.val - 1 + 1 < k := by
        have := band.isLt
        omega
      have hklarge : 0 < k - 1 := by omega
      simp [radialTileSpecialRightTarget, hj,
        radialTileVerticalClass, Nat.ne_of_gt hklarge]
      omega

private theorem radialTileVerticalClass_final_rowOne
    (k : ℕ) (hk : 0 < k) (band position : Fin k) :
    radialTileVerticalClass
      (radialTileFinalPerm k hk (band, (1, position))) =
      radialTileVerticalClass (band, (1, position)) := by
  by_cases hregular : position.val + 1 < k
  · rw [radialTileFinalPerm_rowOne_regular k hk band position hregular]
    by_cases hzero : position.val = 0
    · simp [radialBandSlotNext, radialTileVerticalClass, hzero]
    · simp [radialBandSlotNext, radialTileVerticalClass, hzero]
  · have hlast : position.val = k - 1 := by
      have := position.isLt
      omega
    have hposition : position = ⟨k - 1, by omega⟩ := Fin.ext hlast
    rw [hposition]
    by_cases hnonfinal : band.val + 1 < k
    · rw [radialTileFinalPerm_rowOne_last_nonfinalBand
        k hk band hnonfinal]
      simp [radialTileSpecialLeftTarget, hnonfinal,
        radialTileVerticalClass]
      omega
    · have hband : band.val = k - 1 := by
        have := band.isLt
        omega
      rw [radialTileFinalPerm_rowOne_last_finalBand k hk band hband]
      by_cases hkone : k = 1
      · subst k
        simp [radialTileSlotNextPerm_apply, radialBandSlotNext,
          radialTileVerticalClass]
      · have hklarge : 0 < k - 1 := by omega
        simp [radialTileSlotNextPerm_apply, radialBandSlotNext,
          radialTileVerticalClass, Nat.ne_of_gt hklarge]

private theorem radialTileVerticalClass_final_upper
    (k : ℕ) (hk : 0 < k) (slot : RadialTileSlot k)
    (hupper : radialTileBlueVertical slot = true) :
    radialTileVerticalClass (radialTileFinalPerm k hk slot) =
      radialTileVerticalClass slot := by
  rcases slot with ⟨band, row, position⟩
  fin_cases row
  · exact radialTileVerticalClass_final_rowZero k hk band position
  · exact radialTileVerticalClass_final_rowOne k hk band position
  · simp [radialTileBlueVertical] at hupper
  · simp [radialTileBlueVertical] at hupper

theorem radialTileVerticalClass_chosenBlue
    (k : ℕ) (hk : 0 < k) (slot : RadialTileSlot k) :
    radialTileVerticalClass
      (radialTileChosenBlueMate k hk true slot) =
      radialTileVerticalClass slot := by
  by_cases hselected : radialTileBlueVertical slot = true
  · simp only [radialTileChosenBlueMate, ite_eq_left hselected]
    exact radialTileVerticalClass_final_upper k hk slot hselected
  · let prior := (radialTileFinalPerm k hk).symm slot
    have hprior : radialTileBlueVertical prior = true := by
      have hflip := radialTileBlueVertical_final_flip k hk prior
      rw [(radialTileFinalPerm k hk).apply_symm_apply] at hflip
      cases hcolor : radialTileBlueVertical slot <;> simp_all
    have hclass := radialTileVerticalClass_final_upper
      k hk prior hprior
    rw [(radialTileFinalPerm k hk).apply_symm_apply] at hclass
    simpa only [radialTileChosenBlueMate, ite_eq_right hselected] using hclass.symm

theorem radialTileChosenPathClass_chosenBlue
    (k : ℕ) (hk : 0 < k) (vertical : Bool)
    (slot : RadialTileSlot k) :
    radialTileChosenPathClass vertical
      (radialTileChosenBlueMate k hk vertical slot) =
      radialTileChosenPathClass vertical slot := by
  cases vertical
  · exact radialTileHorizontalClass_chosenBlue k hk slot
  · exact radialTileVerticalClass_chosenBlue k hk slot

/-- Local adjacency by one red or selected blue edge. -/
def radialTileChosenAdj
    (k : ℕ) (hk : 0 < k) (vertical : Bool)
    (first second : RadialTileSlot k) : Prop :=
  second = radialTileRedSlotPairing k hk first ∨
    second = radialTileChosenBlueMate k hk vertical first

def radialTileChosenConnected
    (k : ℕ) (hk : 0 < k) (vertical : Bool) :
    RadialTileSlot k → RadialTileSlot k → Prop :=
  Relation.EqvGen (radialTileChosenAdj k hk vertical)

theorem radialTileChosenConnected_red
    (k : ℕ) (hk : 0 < k) (vertical : Bool)
    (slot : RadialTileSlot k) :
    radialTileChosenConnected k hk vertical slot
      (radialTileRedSlotPairing k hk slot) :=
  Relation.EqvGen.rel _ _ (Or.inl rfl)

theorem radialTileChosenConnected_blue
    (k : ℕ) (hk : 0 < k) (vertical : Bool)
    (slot : RadialTileSlot k) :
    radialTileChosenConnected k hk vertical slot
      (radialTileChosenBlueMate k hk vertical slot) :=
  Relation.EqvGen.rel _ _ (Or.inr rfl)

/-- Every connected selected path stays in one diagonal class. -/
theorem radialTileChosenConnected_class
    (k : ℕ) (hk : 0 < k) (vertical : Bool)
    (first second : RadialTileSlot k)
    (hconnected : radialTileChosenConnected k hk vertical first second) :
    radialTileChosenPathClass vertical first =
      radialTileChosenPathClass vertical second := by
  induction hconnected with
  | rel first second hedge =>
      rcases hedge with hred | hblue
      · rw [hred]
        exact (radialTileChosenPathClass_redPairing k hk vertical first).symm
      · rw [hblue]
        exact (radialTileChosenPathClass_chosenBlue k hk vertical first).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ihfirst ihsecond => exact ihfirst.trans ihsecond

end Undec.Core.Holant.Problem
