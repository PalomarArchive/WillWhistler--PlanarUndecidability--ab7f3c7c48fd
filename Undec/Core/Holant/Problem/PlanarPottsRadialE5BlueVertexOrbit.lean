module

public import Undec.Core.Holant.Problem.PlanarPottsRadialE5BlueRedPartition
public import Undec.Core.Holant.Source.PermutationSmallCycleClosed

/-!
# Old trivalent blue vertices in the final E5 input

Red-only subdivision preserves each old rotation entry. Thus every
tile-slot vertex remains an exact three-dart rotation orbit in the
final public input, including the source-joined boundary ports.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation

/-- One old dart of a physical tile-slot vertex in the final E5 map. -/
noncomputable def radialE5BlueMainDart
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (tile : Fin source.val.edgeCount)
    (slot : RadialTileSlot k) (mode : Fin 3) :
    Fin (radialSourceE5Input source k hk).val.dartCount :=
  (radialSourceJoinedRedSubdivisionState source.val source.property.1
    k hk (radialSourceJoinedMap_isPlane_of_source
      source.val source.property k hk)
    (pottsE5RedPathLength k source.val.edgeCount - 1)).oldDart
      (radialJoinedBlueSlotDart source.val source.property.1
        k hk tile slot mode)

/-- The exact three-dart main rotation survives the red-only E5
writer. -/
theorem radialE5BlueMainDart_rotation
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (tile : Fin source.val.edgeCount)
    (slot : RadialTileSlot k) (mode : Fin 3) :
    (radialSourceE5Input source k hk).val.rotation
        (radialE5BlueMainDart source k hk tile slot mode) =
      radialE5BlueMainDart source k hk tile slot
        (radialTileLocalRotate
          (radialTileRedSide
            ((radialTileVertexLabelEquiv k hk).symm slot)) mode) := by
  let hplane := radialSourceJoinedMap_isPlane_of_source
    source.val source.property k hk
  let extra := pottsE5RedPathLength k source.val.edgeCount - 1
  let state := radialSourceJoinedRedSubdivisionState source.val
    source.property.1 k hk hplane extra
  let label := (radialTileVertexLabelEquiv k hk).symm slot
  have hrot := radialSourceJoinedRedSubdivision_rotation_old
    source.val source.property.1 k hk hplane extra
    (radialJoinedBlueSlotDart source.val source.property.1
      k hk tile slot mode)
  change state.input.val.rotation
      (state.oldDart (radialJoinedBlueSlotDart source.val
        source.property.1 k hk tile slot mode)) =
    state.oldDart ((radialSourceJoinedMap source.val source.property.1
      k hk).rotation
        (radialJoinedBlueSlotDart source.val source.property.1
          k hk tile slot mode)) at hrot
  have hmain := radialSourceJoinedMap_rotation_main
    source.val source.property.1 k hk tile label mode
  change (radialSourceJoinedMap source.val source.property.1 k hk).rotation
      (radialJoinedBlueSlotDart source.val source.property.1
        k hk tile slot mode) =
    radialJoinedBlueSlotDart source.val source.property.1 k hk tile slot
      (radialTileLocalRotate (radialTileRedSide label) mode) at hmain
  rw [hmain] at hrot
  exact hrot

/-- A final dart in the old physical tile-slot orbit is one of its
three named old darts. -/
theorem radialE5BlueMainDart_orbit_modes
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (tile : Fin source.val.edgeCount)
    (slot : RadialTileSlot k)
    (dart : Fin (radialSourceE5Input source k hk).val.dartCount)
    (hsame : ((radialSourceE5Input source k hk).val.rotationPermutation
      (radialSourceE5Input source k hk).property.1).SameCycle
        (radialE5BlueMainDart source k hk tile slot 0) dart) :
    ∃ mode : Fin 3,
      dart = radialE5BlueMainDart source k hk tile slot mode := by
  let input := radialSourceE5Input source k hk
  let rotation := input.val.rotationPermutation input.property.1
  let label := (radialTileVertexLabelEquiv k hk).symm slot
  have hmode (mode : Fin 3) :
      rotation (radialE5BlueMainDart source k hk tile slot mode) =
        radialE5BlueMainDart source k hk tile slot
          (radialTileLocalRotate (radialTileRedSide label) mode) := by
    simpa only [rotation, input, label,
      MapCode.rotationPermutation_apply] using
      radialE5BlueMainDart_rotation source k hk tile slot mode
  cases hside : radialTileRedSide label
  · have hfirst : rotation (radialE5BlueMainDart
        source k hk tile slot 0) =
          radialE5BlueMainDart source k hk tile slot 1 := by
      simpa [radialTileLocalRotate, hside] using hmode 0
    have hsecond : rotation (radialE5BlueMainDart
        source k hk tile slot 1) =
          radialE5BlueMainDart source k hk tile slot 2 := by
      simpa [radialTileLocalRotate, hside] using hmode 1
    have hthird : rotation (radialE5BlueMainDart
        source k hk tile slot 2) =
          radialE5BlueMainDart source k hk tile slot 0 := by
      simpa [radialTileLocalRotate, hside] using hmode 2
    rcases sameCycle_mem_three rotation _ _ _ dart
      hfirst hsecond hthird hsame with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · have hfirst : rotation (radialE5BlueMainDart
        source k hk tile slot 0) =
          radialE5BlueMainDart source k hk tile slot 2 := by
      simpa [radialTileLocalRotate, hside] using hmode 0
    have hsecond : rotation (radialE5BlueMainDart
        source k hk tile slot 2) =
          radialE5BlueMainDart source k hk tile slot 1 := by
      simpa [radialTileLocalRotate, hside] using hmode 2
    have hthird : rotation (radialE5BlueMainDart
        source k hk tile slot 1) =
          radialE5BlueMainDart source k hk tile slot 0 := by
      simpa [radialTileLocalRotate, hside] using hmode 1
    rcases sameCycle_mem_three rotation _ _ _ dart
      hfirst hsecond hthird hsame with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩

end Undec.Core.Holant.Problem
