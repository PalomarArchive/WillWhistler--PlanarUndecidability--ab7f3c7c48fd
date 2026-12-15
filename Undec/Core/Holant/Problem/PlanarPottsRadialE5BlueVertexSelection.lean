module

public import Undec.Core.Holant.Problem.PlanarPottsRadialE5BlueVertexOrbit
public import Undec.Core.Holant.Problem.PlanarPottsRadialE5SelectedPath

/-!
# Degree-one exclusion at an old E5 blue vertex

An old tile-slot vertex still has exactly three darts. If its red dart
is selected, absence of selected degree one forces at least one of its
two blue darts to be selected. The selection is on physical final-map
darts, with no abstract graph identification assumed.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

/-- A selected red leg and no selected degree-one old vertex force
selection of an incident blue dart in the final E5 map. -/
theorem radialE5BlueMainDart_cover_of_no_degree_one
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (tile : Fin source.val.edgeCount) (slot : RadialTileSlot k)
    (selectedDarts : Finset
      (Fin (radialSourceE5Input source k hk).val.dartCount))
    (hred : radialE5BlueMainDart source k hk tile slot 2 ∈ selectedDarts)
    (hno : ¬ HasSelectedDartDegreeOneAt
      (radialSourceE5Input source k hk) selectedDarts
      (radialE5BlueMainDart source k hk tile slot 0)) :
    radialE5BlueMainDart source k hk tile slot 0 ∈ selectedDarts ∨
      radialE5BlueMainDart source k hk tile slot 1 ∈ selectedDarts := by
  let input := radialSourceE5Input source k hk
  let rotation := input.val.rotationPermutation input.property.1
  let first := radialE5BlueMainDart source k hk tile slot 0
  let second := radialE5BlueMainDart source k hk tile slot 1
  let red := radialE5BlueMainDart source k hk tile slot 2
  let label := (radialTileVertexLabelEquiv k hk).symm slot
  have horbit : rotation.SameCycle first red := by
    cases hside : radialTileRedSide label
    · have hfirst : rotation first = second := by
        simpa [rotation, input, first, second, label,
          radialTileLocalRotate, hside,
          MapCode.rotationPermutation_apply] using
          radialE5BlueMainDart_rotation source k hk tile slot 0
      have hsecond : rotation second = red := by
        simpa [rotation, input, second, red, label,
          radialTileLocalRotate, hside,
          MapCode.rotationPermutation_apply] using
          radialE5BlueMainDart_rotation source k hk tile slot 1
      have hcycleFirst : rotation.SameCycle first second :=
        ⟨1, by simpa using hfirst⟩
      have hcycleSecond : rotation.SameCycle second red :=
        ⟨1, by simpa using hsecond⟩
      exact hcycleFirst.trans hcycleSecond
    · have hfirst : rotation first = red := by
        simpa [rotation, input, first, red, label,
          radialTileLocalRotate, hside,
          MapCode.rotationPermutation_apply] using
          radialE5BlueMainDart_rotation source k hk tile slot 0
      exact ⟨1, by simpa using hfirst⟩
  by_cases hfirst : first ∈ selectedDarts
  · exact Or.inl hfirst
  by_cases hsecond : second ∈ selectedDarts
  · exact Or.inr hsecond
  exfalso
  apply hno
  refine ⟨red, hred, ?_, ?_⟩
  · exact (canonicalOrbitIndex_eq_iff_sameCycle rotation red first).mpr
      horbit.symm
  · intro other hselected hsame
    have hcycle : rotation.SameCycle first other :=
      ((canonicalOrbitIndex_eq_iff_sameCycle rotation other first).mp
        hsame).symm
    obtain ⟨mode, hmode⟩ :=
      radialE5BlueMainDart_orbit_modes
        source k hk tile slot other hcycle
    fin_cases mode
    · rw [hmode] at hselected
      exact False.elim (hfirst hselected)
    · rw [hmode] at hselected
      exact False.elim (hsecond hselected)
    · exact hmode

/-- A physical no-degree-one hypothesis gives the local selected
blue-site cover when the two blue dart selection bits are identified
with their final sorted edge indices. -/
theorem radialE5BlueSite_cover_of_physical_no_degree_one
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (selectedSites : Finset
      (Fin source.val.edgeCount × RadialTileSlot k))
    (selectedDarts : Finset
      (Fin (radialSourceE5Input source k hk).val.dartCount))
    (tile : Fin source.val.edgeCount) (slot : RadialTileSlot k)
    (hred : radialE5BlueMainDart source k hk tile slot 2 ∈ selectedDarts)
    (hno : ¬ HasSelectedDartDegreeOneAt
      (radialSourceE5Input source k hk) selectedDarts
      (radialE5BlueMainDart source k hk tile slot 0))
    (hout : radialE5BlueMainDart source k hk tile slot 0 ∈ selectedDarts ↔
      (tile, slot) ∈ selectedSites)
    (hin : radialE5BlueMainDart source k hk tile slot 1 ∈ selectedDarts ↔
      (tile, (radialTileFinalPerm k hk).symm slot) ∈ selectedSites) :
    slot ∈ radialJoinedSelectedBlueAtTile source.val k selectedSites tile ∨
      (radialTileFinalPerm k hk).symm slot ∈
        radialJoinedSelectedBlueAtTile source.val k selectedSites tile := by
  rcases radialE5BlueMainDart_cover_of_no_degree_one
    source k hk tile slot selectedDarts hred hno with hzero | hone
  · exact Or.inl (by
      simp [radialJoinedSelectedBlueAtTile, hout.mp hzero])
  · exact Or.inr (by
      simp [radialJoinedSelectedBlueAtTile, hin.mp hone])

/-- Under the same exact selection identifications, the physical
degree-one exclusion implies the numerical local degree is not one. -/
theorem radialE5BlueLocalSelectedDegree_ne_one_of_physical
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (selectedSites : Finset
      (Fin source.val.edgeCount × RadialTileSlot k))
    (selectedDarts : Finset
      (Fin (radialSourceE5Input source k hk).val.dartCount))
    (tile : Fin source.val.edgeCount) (slot : RadialTileSlot k)
    (hred : radialE5BlueMainDart source k hk tile slot 2 ∈ selectedDarts)
    (hno : ¬ HasSelectedDartDegreeOneAt
      (radialSourceE5Input source k hk) selectedDarts
      (radialE5BlueMainDart source k hk tile slot 0))
    (hout : radialE5BlueMainDart source k hk tile slot 0 ∈ selectedDarts ↔
      (tile, slot) ∈ selectedSites)
    (hin : radialE5BlueMainDart source k hk tile slot 1 ∈ selectedDarts ↔
      (tile, (radialTileFinalPerm k hk).symm slot) ∈ selectedSites) :
    radialBlueLocalSelectedDegree k hk
      (radialJoinedSelectedBlueAtTile source.val k selectedSites tile)
        slot ≠ 1 := by
  have hcover := radialE5BlueSite_cover_of_physical_no_degree_one
    source k hk selectedSites selectedDarts tile slot hred hno hout hin
  rcases hcover with hout' | hin'
  · simp [radialBlueLocalSelectedDegree, hout']
    split_ifs <;> omega
  · by_cases hout' : slot ∈
        radialJoinedSelectedBlueAtTile source.val k selectedSites tile
    · simp [radialBlueLocalSelectedDegree, hout']
      split_ifs; omega
    · simp [radialBlueLocalSelectedDegree, hout', hin']

end Undec.Core.Holant.Problem
