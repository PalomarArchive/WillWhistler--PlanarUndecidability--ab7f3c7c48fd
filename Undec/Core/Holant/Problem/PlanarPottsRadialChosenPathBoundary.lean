module

public import Undec.Core.Holant.Problem.PlanarPottsRadialChosenVerticalReachability
public import Undec.Core.Holant.Problem.PlanarPottsRadialChosenHorizontalReachability
public import Undec.Core.Holant.Source.TwoInvolutionBoundaryParity

/-!
# Boundary endpoints of the selected radial matchings

The chosen blue matching has no fixed slot. The red matching fixes
precisely the boundary ports. Each numeric diagonal class has only
the two ports specified by its phase and index.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

private theorem radialTileFinalPerm_ne_self
    (k : ℕ) (hk : 0 < k) (slot : RadialTileSlot k) :
    radialTileFinalPerm k hk slot ≠ slot := by
  intro heq
  have hflip := radialTileBlueVertical_final_flip k hk slot
  rw [heq] at hflip
  cases hcolour : radialTileBlueVertical slot <;> simp [hcolour] at hflip

theorem radialTileChosenBlueMate_ne_self
    (k : ℕ) (hk : 0 < k) (vertical : Bool)
    (slot : RadialTileSlot k) :
    radialTileChosenBlueMate k hk vertical slot ≠ slot := by
  by_cases hselected : radialTileBlueVertical slot = vertical
  · simp only [radialTileChosenBlueMate, ite_eq_left hselected]
    exact radialTileFinalPerm_ne_self k hk slot
  · simp only [radialTileChosenBlueMate, ite_eq_right hselected]
    intro heq
    apply radialTileFinalPerm_ne_self k hk slot
    have h := congrArg (radialTileFinalPerm k hk) heq
    simpa using h.symm

theorem radialTileRedSlotPairing_fixed_iff_boundary
    (k : ℕ) (hk : 0 < k) (slot : RadialTileSlot k) :
    radialTileRedSlotPairing k hk slot = slot ↔
      ∃ port : RadialBoundaryPort k,
        slot = radialBoundaryPortSlot hk port := by
  constructor
  · intro hfixed
    obtain ⟨label, hlabel⟩ :=
      (radialTileVertexLabelEquiv k hk).surjective slot
    rcases label with port | ⟨site, side⟩
    · exact ⟨port, by rw [← hlabel]; rfl⟩
    · cases side
      · have hslot : slot = radialRedSiteNortheastSlot site := by
          rw [← hlabel]
          rfl
        rw [hslot, radialTileRedSlotPairing_northeast] at hfixed
        exact False.elim (radialRedSiteSlots_ne site hfixed.symm)
      · have hslot : slot = radialRedSiteSouthwestSlot site := by
          rw [← hlabel]
          rfl
        rw [hslot, radialTileRedSlotPairing_southwest] at hfixed
        exact False.elim (radialRedSiteSlots_ne site hfixed)
  · rintro ⟨port, rfl⟩
    exact radialTileRedSlotPairing_boundary k hk port

theorem radialTilePortPathClass_eq_or_mate
    (k : ℕ) (hk : 0 < k) (vertical : Bool)
    (first second : RadialBoundaryPort k)
    (hsame : radialTilePortPathClass k vertical first =
      radialTilePortPathClass k vertical second) :
    second = first ∨
      second = (radialK1PortSideMate vertical first.1, first.2) := by
  rcases first with ⟨firstSide, firstIndex⟩
  rcases second with ⟨secondSide, secondIndex⟩
  cases vertical <;> fin_cases firstSide <;> fin_cases secondSide <;>
    simp [radialTilePortPathClass, radialK1PortSideMate,
      Equiv.Perm.mul_apply, Equiv.swap_apply_def] at hsame ⊢ <;> omega

private theorem radialTileRedSlotPairing_involutive
    (k : ℕ) (hk : 0 < k) :
    Function.Involutive (radialTileRedSlotPairing k hk) := by
  intro slot
  obtain ⟨label, rfl⟩ :=
    (radialTileVertexLabelEquiv k hk).surjective slot
  simp only [radialTileRedSlotPairing, Equiv.trans_apply,
    Equiv.symm_apply_apply]
  exact congrArg (radialTileVertexLabelEquiv k hk)
    (show (radialTileRedLabelPairing k)
        ((radialTileRedLabelPairing k) label) = label by
      change radialTileRedLabelMate (radialTileRedLabelMate label) = label
      exact radialTileRedLabelMate_involutive k label)

theorem radialTileBoundaryMate_connected
    (k : ℕ) (hk : 0 < k) (vertical : Bool)
    (port : RadialBoundaryPort k) :
    radialTileChosenConnected k hk vertical
      (radialBoundaryPortSlot hk port)
      (radialBoundaryPortSlot hk
        (radialK1PortSideMate vertical port.1, port.2)) := by
  let red := radialTileRedSlotPairing k hk
  let blue := radialTileChosenBluePairing k hk vertical
  let root := radialBoundaryPortSlot hk port
  have hred : Function.Involutive red :=
    radialTileRedSlotPairing_involutive k hk
  have hblue : Function.Involutive blue :=
    radialTileChosenBlueMate_involutive k hk vertical
  have hblueFree : ∀ slot, blue slot ≠ slot :=
    radialTileChosenBlueMate_ne_self k hk vertical
  have hequiv : Equivalence
      (radialTileChosenConnected k hk vertical) :=
    Relation.EqvGen.is_equivalence _
  have hredStep (slot : RadialTileSlot k) :
      radialTileChosenConnected k hk vertical slot (red slot) :=
    radialTileChosenConnected_red k hk vertical slot
  have hblueStep (slot : RadialTileSlot k) :
      radialTileChosenConnected k hk vertical slot (blue slot) :=
    radialTileChosenConnected_blue k hk vertical slot
  have hfixed : red root = root :=
    radialTileRedSlotPairing_boundary k hk port
  obtain ⟨second, hconnected, hsecondFixed, hsecondNe⟩ :=
    Undec.Core.Holant.Source.twoInvolutions_component_secondFixedPoint
      red blue hred hblue hblueFree
      (radialTileChosenConnected k hk vertical) hequiv
      hredStep hblueStep root root (hequiv.refl root) hfixed
  obtain ⟨otherPort, hsecondPort⟩ :=
    (radialTileRedSlotPairing_fixed_iff_boundary
      k hk second).mp hsecondFixed
  have hclass : radialTilePortPathClass k vertical port =
      radialTilePortPathClass k vertical otherPort := by
    have hsame := radialTileChosenConnected_class
      k hk vertical root second hconnected
    rw [hsecondPort] at hsame
    simpa only [root, radialTileChosenPathClass_boundary] using hsame
  rcases radialTilePortPathClass_eq_or_mate
      k hk vertical port otherPort hclass with heq | heq
  · subst otherPort
    exact False.elim (hsecondNe hsecondPort)
  · rw [hsecondPort, heq] at hconnected
    exact hconnected

end Undec.Core.Holant.Problem
