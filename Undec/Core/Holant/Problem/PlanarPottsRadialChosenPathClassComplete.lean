module

public import Undec.Core.Holant.Problem.PlanarPottsRadialChosenPathBoundary

/-!
# Exact selected paths inside the radial tile

The connected components of the selected red and blue matchings are
exactly the numeric diagonal classes. Each class reaches the two
prescribed boundary ports, so there is no extra closed component
inside a tile.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

theorem radialTileChosen_reaches_boundary
    (k : ℕ) (hk : 0 < k) (vertical : Bool)
    (slot : RadialTileSlot k) :
    ∃ port : RadialBoundaryPort k,
      radialTileChosenConnected k hk vertical slot
        (radialBoundaryPortSlot hk port) := by
  cases vertical
  · exact radialTileChosenHorizontal_reaches_boundary k hk slot
  · exact radialTileChosenVertical_reaches_boundary k hk slot

/-- Two slots belong to the same selected local path exactly when
their diagonal class numbers agree. -/
theorem radialTileChosenConnected_iff_class
    (k : ℕ) (hk : 0 < k) (vertical : Bool)
    (first second : RadialTileSlot k) :
    radialTileChosenConnected k hk vertical first second ↔
      radialTileChosenPathClass vertical first =
        radialTileChosenPathClass vertical second := by
  constructor
  · exact radialTileChosenConnected_class k hk vertical first second
  · intro hclass
    obtain ⟨firstPort, hfirst⟩ :=
      radialTileChosen_reaches_boundary k hk vertical first
    obtain ⟨secondPort, hsecond⟩ :=
      radialTileChosen_reaches_boundary k hk vertical second
    have hportClass : radialTilePortPathClass k vertical firstPort =
        radialTilePortPathClass k vertical secondPort := by
      have hfirstClass := radialTileChosenConnected_class
        k hk vertical first _ hfirst
      have hsecondClass := radialTileChosenConnected_class
        k hk vertical second _ hsecond
      rw [radialTileChosenPathClass_boundary] at hfirstClass hsecondClass
      omega
    have hports : radialTileChosenConnected k hk vertical
        (radialBoundaryPortSlot hk firstPort)
        (radialBoundaryPortSlot hk secondPort) := by
      rcases radialTilePortPathClass_eq_or_mate
        k hk vertical firstPort secondPort hportClass with heq | heq
      · subst secondPort
        exact Relation.EqvGen.refl _
      · rw [heq]
        exact radialTileBoundaryMate_connected k hk vertical firstPort
    exact Relation.EqvGen.trans _ _ _ hfirst
      (Relation.EqvGen.trans _ _ _ hports
        (Relation.EqvGen.symm _ _ hsecond))

/-- A selected local path meets exactly its prescribed pair of
boundary ports. -/
theorem radialTileChosenBoundaryConnected_iff
    (k : ℕ) (hk : 0 < k) (vertical : Bool)
    (first second : RadialBoundaryPort k) :
    radialTileChosenConnected k hk vertical
        (radialBoundaryPortSlot hk first)
        (radialBoundaryPortSlot hk second) ↔
      second = first ∨
        second = (radialK1PortSideMate vertical first.1, first.2) := by
  constructor
  · intro hconnected
    have hclass := radialTileChosenConnected_class
      k hk vertical _ _ hconnected
    rw [radialTileChosenPathClass_boundary,
      radialTileChosenPathClass_boundary] at hclass
    exact radialTilePortPathClass_eq_or_mate
      k hk vertical first second hclass
  · rintro (rfl | rfl)
    · exact Relation.EqvGen.refl _
    · exact radialTileBoundaryMate_connected k hk vertical first

end Undec.Core.Holant.Problem
