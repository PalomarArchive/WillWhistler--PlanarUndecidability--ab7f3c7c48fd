module

public import Undec.Core.Holant.Problem.PlanarPottsRadialRedEdgeSites
public import Undec.Core.Holant.Source.PermutationSmallCycleClosed

/-!
# Blue-cycle vertex incidence in the compact radial map

Every main tile vertex has two blue darts and one red dart. The
source-indexed joins edit only fixed boundary leaves, so this exact
three-dart rotation survives in the joined map, including at its
boundary ports.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation

/-- Repeated tile placement commutes with the vertex rotation. -/
theorem radialRepeatedDart_rotation
    (k : ℕ) (hk : 0 < k) (count : ℕ)
    (tile : Fin count) (dart : Fin (RadialTileDartCount k)) :
    (repeatedRadialTileMapCode k hk count).rotation
        (radialRepeatedDart k hk count tile dart) =
      radialRepeatedDart k hk count tile
        ((radialTileArithmeticMapCode k hk).rotation dart) := by
  induction count with
  | zero => exact Fin.elim0 tile
  | succ count ih =>
      by_cases hlt : tile.val < count
      · let oldTile : Fin count := ⟨tile.val, hlt⟩
        have hnumber (point : Fin (RadialTileDartCount k)) :
            radialRepeatedDart k hk (count + 1) tile point =
              finSumFinEquiv (Sum.inl
                (radialRepeatedDart k hk count oldTile point)) := by
          apply Fin.ext
          simp only [radialRepeatedDart_val,
            finSumFinEquiv_apply_left, Fin.val_castAdd]
          rfl
        change ((repeatedRadialTileMapCode k hk count).disjointSum
            (radialTileArithmeticMapCode k hk)).rotation
            (radialRepeatedDart k hk (count + 1) tile dart) =
          radialRepeatedDart k hk (count + 1) tile
            ((radialTileArithmeticMapCode k hk).rotation dart)
        rw [hnumber dart,
          hnumber ((radialTileArithmeticMapCode k hk).rotation dart),
          MapCode.disjointSum_rotation_left, ih oldTile]
      · have heq : tile.val = count := by omega
        have hnumber (point : Fin (RadialTileDartCount k)) :
            radialRepeatedDart k hk (count + 1) tile point =
              finSumFinEquiv (Sum.inr point) := by
          apply Fin.ext
          simp only [radialRepeatedDart_val,
            finSumFinEquiv_apply_right, Fin.val_natAdd,
            repeatedRadialTileMapCode_dartCount]
          simp [heq]
        change ((repeatedRadialTileMapCode k hk count).disjointSum
            (radialTileArithmeticMapCode k hk)).rotation
            (radialRepeatedDart k hk (count + 1) tile dart) =
          radialRepeatedDart k hk (count + 1) tile
            ((radialTileArithmeticMapCode k hk).rotation dart)
        rw [hnumber dart,
          hnumber ((radialTileArithmeticMapCode k hk).rotation dart)]
        exact MapCode.disjointSum_rotation_right
          (repeatedRadialTileMapCode k hk count)
          (radialTileArithmeticMapCode k hk) dart

/-- Numeric dart of one main tile vertex in the compact joined map. -/
def radialJoinedMainDart
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (tile : Fin code.edgeCount)
    (label : RadialTileVertexLabel k) (mode : Fin 3) :
    Fin (radialSourceJoinedMap code hwell k hk).dartCount :=
  radialRepeatedDart k hk code.edgeCount tile
    (radialTileDartNumberEquiv k (.inl (label, mode)))

private theorem radialTileArithmetic_main_ne_fixed
    (k : ℕ) (hk : 0 < k)
    (label : RadialTileVertexLabel k) (mode : Fin 3) :
    (radialTileArithmeticMapCode k hk).rotation
        (radialTileDartNumberEquiv k (.inl (label, mode))) ≠
      radialTileDartNumberEquiv k (.inl (label, mode)) := by
  rw [radialTileArithmeticMapCode_rotation_encode]
  intro heq
  have htyped := (radialTileDartNumberEquiv k).injective heq
  have hmode : radialTileLocalRotate
      (radialTileRedSide label) mode = mode := by
    exact (Prod.mk.inj (Sum.inl.inj htyped)).2
  exact radialTileLocalRotate_ne _ _ hmode

private theorem radialRepeated_main_ne_fixed
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (tile : Fin code.edgeCount)
    (label : RadialTileVertexLabel k) (mode : Fin 3) :
    (repeatedRadialTileMapCode k hk code.edgeCount).rotation
        (radialJoinedMainDart code hwell k hk tile label mode) ≠
      radialJoinedMainDart code hwell k hk tile label mode := by
  unfold radialJoinedMainDart
  rw [radialRepeatedDart_rotation]
  intro heq
  have hpair :
      (tile, (radialTileArithmeticMapCode k hk).rotation
          (radialTileDartNumberEquiv k (.inl (label, mode)))) =
        (tile, radialTileDartNumberEquiv k (.inl (label, mode))) :=
    radialRepeatedDart_injective k hk code.edgeCount heq
  exact radialTileArithmetic_main_ne_fixed k hk label mode
    (Prod.mk.inj hpair).2

/-- Source leaf joins preserve the exact local rotation of every
blue-cycle vertex, including those with a boundary red leg. -/
theorem radialSourceJoinedMap_rotation_main
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (tile : Fin code.edgeCount)
    (label : RadialTileVertexLabel k) (mode : Fin 3) :
    (radialSourceJoinedMap code hwell k hk).rotation
        (radialJoinedMainDart code hwell k hk tile label mode) =
      radialJoinedMainDart code hwell k hk tile label
        (radialTileLocalRotate (radialTileRedSide label) mode) := by
  have hother : radialJoinedMainDart code hwell k hk tile label mode ∉
      MapCode.leafPairEndpoints
        (radialIndexedLeafPairs code hwell k hk) := by
    intro hmem
    exact radialRepeated_main_ne_fixed code hwell k hk tile label mode
      (radialIndexedLeafPairs_fixed code hwell k hk _ hmem)
  rw [radialSourceJoinedMap_rotation_other code hwell k hk _ hother,
    show (repeatedRadialTileMapCode k hk code.edgeCount).rotation
        (radialJoinedMainDart code hwell k hk tile label mode) =
      (repeatedRadialTileMapCode k hk code.edgeCount).rotation
        (radialRepeatedDart k hk code.edgeCount tile
          (radialTileDartNumberEquiv k (.inl (label, mode)))) from rfl,
    radialRepeatedDart_rotation,
    radialTileArithmeticMapCode_rotation_encode]
  rfl

/-- Among the three darts of one main vertex, precisely mode two is
red; the source leaf join does not change this classifier. -/
theorem radialSourceJoinedMap_main_red_iff
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (tile : Fin code.edgeCount)
    (label : RadialTileVertexLabel k) (mode : Fin 3) :
    radialSourceJoinedDartIsRed code hwell k hk
      (radialJoinedMainDart code hwell k hk tile label mode) = true ↔
      mode.val = 2 := by
  unfold radialSourceJoinedDartIsRed radialJoinedMainDart
  rw [radialRepeatedNumericDartIsRed_repeatedDart]
  simp [radialTileNumericDartIsRed, radialTileDartIsRed]

/-- Every dart in a physical main-vertex rotation orbit is one of its
three displayed modes. The other boundary-leaf darts form separate
two-cycles after joining. -/
theorem radialSourceJoinedMap_main_orbit_modes
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (tile : Fin code.edgeCount)
    (label : RadialTileVertexLabel k)
    (dart : Fin (radialSourceJoinedMap code hwell k hk).dartCount)
    (hsame : ((radialSourceJoinedMap code hwell k hk).rotationPermutation
      (radialSourceJoinedMap_wellFormed code hwell k hk)).SameCycle
        (radialJoinedMainDart code hwell k hk tile label 0) dart) :
    ∃ mode : Fin 3,
      dart = radialJoinedMainDart code hwell k hk tile label mode := by
  let joined := radialSourceJoinedMap code hwell k hk
  let rotation := joined.rotationPermutation
    (radialSourceJoinedMap_wellFormed code hwell k hk)
  have hmode (mode : Fin 3) :
      rotation (radialJoinedMainDart code hwell k hk tile label mode) =
        radialJoinedMainDart code hwell k hk tile label
          (radialTileLocalRotate (radialTileRedSide label) mode) := by
    simpa only [rotation, joined, MapCode.rotationPermutation_apply] using
      radialSourceJoinedMap_rotation_main
        code hwell k hk tile label mode
  cases hside : radialTileRedSide label
  · have hfirst : rotation
        (radialJoinedMainDart code hwell k hk tile label 0) =
          radialJoinedMainDart code hwell k hk tile label 1 := by
      simpa [radialTileLocalRotate, hside] using hmode 0
    have hsecond : rotation
        (radialJoinedMainDart code hwell k hk tile label 1) =
          radialJoinedMainDart code hwell k hk tile label 2 := by
      simpa [radialTileLocalRotate, hside] using hmode 1
    have hthird : rotation
        (radialJoinedMainDart code hwell k hk tile label 2) =
          radialJoinedMainDart code hwell k hk tile label 0 := by
      simpa [radialTileLocalRotate, hside] using hmode 2
    rcases sameCycle_mem_three rotation _ _ _ dart
      hfirst hsecond hthird hsame with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · have hfirst : rotation
        (radialJoinedMainDart code hwell k hk tile label 0) =
          radialJoinedMainDart code hwell k hk tile label 2 := by
      simpa [radialTileLocalRotate, hside] using hmode 0
    have hsecond : rotation
        (radialJoinedMainDart code hwell k hk tile label 2) =
          radialJoinedMainDart code hwell k hk tile label 1 := by
      simpa [radialTileLocalRotate, hside] using hmode 2
    have hthird : rotation
        (radialJoinedMainDart code hwell k hk tile label 1) =
          radialJoinedMainDart code hwell k hk tile label 0 := by
      simpa [radialTileLocalRotate, hside] using hmode 1
    rcases sameCycle_mem_three rotation _ _ _ dart
      hfirst hsecond hthird hsame with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩

/-- The one red dart in each physical blue-cycle vertex is its
displayed mode-two dart. This applies after all source leaf joins. -/
theorem radialSourceJoinedMap_main_unique_red
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (tile : Fin code.edgeCount)
    (label : RadialTileVertexLabel k)
    (dart : Fin (radialSourceJoinedMap code hwell k hk).dartCount)
    (hsame : ((radialSourceJoinedMap code hwell k hk).rotationPermutation
      (radialSourceJoinedMap_wellFormed code hwell k hk)).SameCycle
        (radialJoinedMainDart code hwell k hk tile label 0) dart)
    (hred : radialSourceJoinedDartIsRed code hwell k hk dart = true) :
    dart = radialJoinedMainDart code hwell k hk tile label 2 := by
  obtain ⟨mode, rfl⟩ :=
    radialSourceJoinedMap_main_orbit_modes
      code hwell k hk tile label dart hsame
  have hmode :=
    (radialSourceJoinedMap_main_red_iff
      code hwell k hk tile label mode).mp hred
  have : mode = (2 : Fin 3) := Fin.ext hmode
  subst mode
  rfl

/-- The main dart at a physical blue-cycle slot, indexed in the
same carrier as the alternating blue-edge selection theorem. -/
noncomputable def radialJoinedBlueSlotDart
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (tile : Fin code.edgeCount)
    (slot : RadialTileSlot k) (mode : Fin 3) :
    Fin (radialSourceJoinedMap code hwell k hk).dartCount :=
  radialJoinedMainDart code hwell k hk tile
    ((radialTileVertexLabelEquiv k hk).symm slot) mode

/-- Every physical blue-cycle slot has exactly one red dart in its
joined-map vertex rotation orbit. -/
theorem radialSourceJoinedMap_blueSlot_unique_red
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (tile : Fin code.edgeCount)
    (slot : RadialTileSlot k)
    (dart : Fin (radialSourceJoinedMap code hwell k hk).dartCount)
    (hsame : ((radialSourceJoinedMap code hwell k hk).rotationPermutation
      (radialSourceJoinedMap_wellFormed code hwell k hk)).SameCycle
        (radialJoinedBlueSlotDart code hwell k hk tile slot 0) dart)
    (hred : radialSourceJoinedDartIsRed code hwell k hk dart = true) :
    dart = radialJoinedBlueSlotDart code hwell k hk tile slot 2 :=
  radialSourceJoinedMap_main_unique_red code hwell k hk tile
    ((radialTileVertexLabelEquiv k hk).symm slot) dart hsame hred

end Undec.Core.Holant.Problem
