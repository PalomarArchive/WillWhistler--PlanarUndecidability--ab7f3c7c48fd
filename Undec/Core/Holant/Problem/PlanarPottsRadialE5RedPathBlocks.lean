module

public import Undec.Core.Holant.Problem.PlanarPottsRadialE5Input
public import Undec.Core.Holant.Problem.PlanarPottsSeriesOutputRotation
public import Mathlib.Tactic

/-!
# Appended vertices on the E5 red paths

The red-only E5 writer processes one compact red edge at a time. Its
site list repeats each red representative `extra` times. These
definitions give the exact output darts of the block at a given red
site and step. The rotation equations certify that each block is a
two-dart vertex, including for source loops and parallel edges.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

noncomputable def radialE5CompactInput
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k) :
    PlanarPottsInput :=
  ⟨radialSourceJoinedMap source.val source.property.1 k hk,
    radialSourceJoinedMap_isPlane_of_source
      source.val source.property k hk⟩

noncomputable def radialE5RedSubdivisionSites
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k) :
    List (Fin (radialSourceJoinedMap source.val source.property.1 k hk).dartCount) :=
  radialSourceJoinedRedSubdivisionSites source.val source.property.1 k hk
    (pottsE5RedPathLength k source.val.edgeCount - 1)

/-- The block numbered `(redSite, step)` in the actual red-only E5
writer. The red-site index follows the explicit compact red-edge site
list; each such site contributes `extra` consecutive blocks. -/
noncomputable def radialE5RedBlockIndex
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (step : Fin (pottsE5RedPathLength k source.val.edgeCount - 1)) :
    Fin (radialE5RedSubdivisionSites source k hk).length :=
  Fin.cast
    (radialSourceJoinedRedSubdivisionSites_length source.val
      source.property.1 k hk
      (pottsE5RedPathLength k source.val.edgeCount - 1)).symm
    (finProdFinEquiv (redSite, step))

@[simp] theorem radialE5RedBlockIndex_val
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (step : Fin (pottsE5RedPathLength k source.val.edgeCount - 1)) :
    (radialE5RedBlockIndex source k hk redSite step).val =
      redSite.val * (pottsE5RedPathLength k source.val.edgeCount - 1) +
        step.val := by
  change (finProdFinEquiv (redSite, step)).val = _
  rw [finProdFinEquiv_apply_val]
  ac_rfl

/-- Low dart of the physical two-dart block at a red-site step. -/
noncomputable def radialE5RedBlockRoot
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (step : Fin (pottsE5RedPathLength k source.val.edgeCount - 1)) :
    Fin (radialSourceE5Input source k hk).val.dartCount :=
  OriginalSeriesState.runAppendedRoot
    (OriginalSeriesState.initial (radialE5CompactInput source k hk))
    (radialE5RedSubdivisionSites source k hk)
    (radialE5RedBlockIndex source k hk redSite step)

/-- High dart of the physical two-dart block at a red-site step. -/
noncomputable def radialE5RedBlockLeaf
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (step : Fin (pottsE5RedPathLength k source.val.edgeCount - 1)) :
    Fin (radialSourceE5Input source k hk).val.dartCount :=
  OriginalSeriesState.runAppendedLeaf
    (OriginalSeriesState.initial (radialE5CompactInput source k hk))
    (radialE5RedSubdivisionSites source k hk)
    (radialE5RedBlockIndex source k hk redSite step)

@[simp] theorem radialE5RedBlockRoot_val
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (step : Fin (pottsE5RedPathLength k source.val.edgeCount - 1)) :
    (radialE5RedBlockRoot source k hk redSite step).val =
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount +
        2 * (redSite.val *
          (pottsE5RedPathLength k source.val.edgeCount - 1) + step.val) := by
  simp [radialE5RedBlockRoot, radialE5CompactInput,
    OriginalSeriesState.initial]

@[simp] theorem radialE5RedBlockLeaf_val
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (step : Fin (pottsE5RedPathLength k source.val.edgeCount - 1)) :
    (radialE5RedBlockLeaf source k hk redSite step).val =
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount +
        2 * (redSite.val *
          (pottsE5RedPathLength k source.val.edgeCount - 1) + step.val) + 1 := by
  simp [radialE5RedBlockLeaf, radialE5CompactInput,
    OriginalSeriesState.initial]

/-- Each physical red-path block is a rotation two-cycle in the final
public E5 input. -/
theorem radialE5RedBlock_rotation_root
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (step : Fin (pottsE5RedPathLength k source.val.edgeCount - 1)) :
    (radialSourceE5Input source k hk).val.rotation
      (radialE5RedBlockRoot source k hk redSite step) =
    radialE5RedBlockLeaf source k hk redSite step := by
  exact OriginalSeriesState.run_rotation_appended_root_at
    (OriginalSeriesState.initial (radialE5CompactInput source k hk))
    (radialE5RedSubdivisionSites source k hk)
    (radialE5RedBlockIndex source k hk redSite step)

theorem radialE5RedBlock_rotation_leaf
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (step : Fin (pottsE5RedPathLength k source.val.edgeCount - 1)) :
    (radialSourceE5Input source k hk).val.rotation
      (radialE5RedBlockLeaf source k hk redSite step) =
    radialE5RedBlockRoot source k hk redSite step := by
  exact OriginalSeriesState.run_rotation_appended_leaf_at
    (OriginalSeriesState.initial (radialE5CompactInput source k hk))
    (radialE5RedSubdivisionSites source k hk)
    (radialE5RedBlockIndex source k hk redSite step)

end Undec.Core.Holant.Problem
