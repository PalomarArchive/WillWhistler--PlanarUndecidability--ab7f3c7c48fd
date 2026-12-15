module

public import Undec.Core.Holant.Problem.PottsMedialRawRowPorts
public import Undec.Core.Holant.Bridge.SuperShadowPlanarEuler
public import Mathlib.Tactic

/-!
# Transport from numeric medial rows to physical cable ports

Each shore's printed row ports relabel to the same physical cable
port set. Their row rotations become the site and equality-turn
rotations used in the width-u Euler certificate.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PottsMedial

open Undec.Core.Holant.Source
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge

/-- Left numeric row and port slots as physical cable ports. -/
noncomputable def sitePortRelabel
    (code : MapCode) (hwell : code.WellFormed) (u : ℕ) :
    Fin code.edgeCount × Fin (4 * u) ≃ CablePort code u :=
  (siteRowEdgeEquiv code hwell u).trans
    (cableEdgeEquiv code u).symm

/-- Right numeric row and port slots as physical cable ports. -/
noncomputable def turnPortRelabel
    (code : MapCode) (hwell : code.WellFormed) (u : ℕ) :
    Fin (code.dartCount * u) × Fin 2 ≃ CablePort code u :=
  (turnRowEdgeEquiv code hwell u).trans
    (cableEdgeEquiv code u).symm

theorem sitePortRelabel_eq
    (code : MapCode) (hwell : code.WellFormed) (u : ℕ)
    (slot : Fin code.edgeCount × Fin (4 * u)) :
    sitePortRelabel code hwell u slot =
      siteCablePortEquiv code hwell u
        ((siteRowNumbering code hwell).symm slot.1, slot.2) := by
  simp [sitePortRelabel, siteRowEdgeEquiv,
    siteNumericEdgeEquiv, Prod.map]

theorem turnPortRelabel_eq
    (code : MapCode) (hwell : code.WellFormed) (u : ℕ)
    (slot : Fin (code.dartCount * u) × Fin 2) :
    turnPortRelabel code hwell u slot =
      turnCablePortEquiv code hwell u
        ((finProdFinEquiv (m := code.dartCount) (n := u)).symm slot.1,
          finTwoEquiv slot.2) := by
  simp [turnPortRelabel, turnRowEdgeEquiv,
    turnNumericEdgeEquiv, Prod.map]

/-- Advancing a printed site row advances the exact physical
four-block rotation. -/
theorem sitePortRelabel_rotation
    (code : MapCode) (hwell : code.WellFormed) (u : ℕ)
    (slot : Fin code.edgeCount × Fin (4 * u)) :
    sitePortRelabel code hwell u
        (slot.1, finRotate (4 * u) slot.2) =
      cableSiteRotation code hwell u
        (sitePortRelabel code hwell u slot) := by
  simp [sitePortRelabel_eq, cableSiteRotation]

/-- Advancing a printed binary turn row flips its two physical
turn ports. -/
theorem turnPortRelabel_rotation
    (code : MapCode) (hwell : code.WellFormed) (u : ℕ)
    (slot : Fin (code.dartCount * u) × Fin 2) :
    turnPortRelabel code hwell u
        (slot.1, finRotate 2 slot.2) =
      cableTurnRotation code hwell u
        (turnPortRelabel code hwell u slot) := by
  rcases slot with ⟨row, port⟩
  fin_cases port
  all_goals
    simp [turnPortRelabel_eq, cableTurnRotation,
      turnCablePortEquiv, finRotate_apply, finTwoEquiv]
  simpa only [MapCode.rotationPermutation_apply] using
    ((code.rotationPermutation hwell).apply_symm_apply row.divNat).symm

/-- Official left row-port positions as physical site ports. -/
noncomputable def rawSitePortEquiv
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput) :
    RowPort (rawCode P u R input).left ≃
      CablePort input.val u :=
  (printedRowPortEquiv R.siteLabel.val
      (siteRowEdgeEquiv input.val input.property.1 u)).symm.trans
    (sitePortRelabel input.val input.property.1 u)

/-- Official right row-port positions as physical equality-turn
ports. -/
noncomputable def rawTurnPortEquiv
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput) :
    RowPort (rawCode P u R input).right ≃
      CablePort input.val u :=
  (printedRowPortEquiv R.turnLabel.val
      (turnRowEdgeEquiv input.val input.property.1 u)).symm.trans
    (turnPortRelabel input.val input.property.1 u)

theorem rawSitePortEquiv_edge
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput)
    (position : RowPort (rawCode P u R input).left) :
    cableEdgeEquiv input.val u (rawSitePortEquiv P u R input position) =
      edgeAt (rawCode P u R input).left position := by
  let printed := printedRowPortEquiv R.siteLabel.val
    (siteRowEdgeEquiv input.val input.property.1 u)
  obtain ⟨slot, rfl⟩ := printed.surjective position
  change cableEdgeEquiv input.val u
      (rawSitePortEquiv P u R input (printed slot)) =
    edgeAt (rowsFromEquiv R.siteLabel.val
      (siteRowEdgeEquiv input.val input.property.1 u))
      (printed slot)
  rw [printedRowPortEquiv_edgeAt]
  change cableEdgeEquiv input.val u
      (sitePortRelabel input.val input.property.1 u
        (printed.symm (printed slot))) =
    siteRowEdgeEquiv input.val input.property.1 u slot
  rw [printed.symm_apply_apply]
  simp [sitePortRelabel]

theorem rawTurnPortEquiv_edge
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput)
    (position : RowPort (rawCode P u R input).right) :
    cableEdgeEquiv input.val u (rawTurnPortEquiv P u R input position) =
      edgeAt (rawCode P u R input).right position := by
  let printed := printedRowPortEquiv R.turnLabel.val
    (turnRowEdgeEquiv input.val input.property.1 u)
  obtain ⟨slot, rfl⟩ := printed.surjective position
  change cableEdgeEquiv input.val u
      (rawTurnPortEquiv P u R input (printed slot)) =
    edgeAt (rowsFromEquiv R.turnLabel.val
      (turnRowEdgeEquiv input.val input.property.1 u))
      (printed slot)
  rw [printedRowPortEquiv_edgeAt]
  change cableEdgeEquiv input.val u
      (turnPortRelabel input.val input.property.1 u
        (printed.symm (printed slot))) =
    turnRowEdgeEquiv input.val input.property.1 u slot
  rw [printed.symm_apply_apply]
  simp [turnPortRelabel]

theorem rawSitePortEquiv_rotation
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput)
    (position : RowPort (rawCode P u R input).left) :
    rawSitePortEquiv P u R input
        (rotateRowPorts (rawCode P u R input).left position) =
      cableSiteRotation input.val input.property.1 u
        (rawSitePortEquiv P u R input position) := by
  let printed := printedRowPortEquiv R.siteLabel.val
    (siteRowEdgeEquiv input.val input.property.1 u)
  obtain ⟨slot, rfl⟩ := printed.surjective position
  change rawSitePortEquiv P u R input
      (rotateRowPorts (rowsFromEquiv R.siteLabel.val
        (siteRowEdgeEquiv input.val input.property.1 u))
          (printed slot)) =
    cableSiteRotation input.val input.property.1 u
      (rawSitePortEquiv P u R input (printed slot))
  rw [printedRowPortEquiv_rotation]
  change sitePortRelabel input.val input.property.1 u
      (printed.symm (printed (slot.1, finRotate (4 * u) slot.2))) =
    cableSiteRotation input.val input.property.1 u
      (sitePortRelabel input.val input.property.1 u
        (printed.symm (printed slot)))
  rw [printed.symm_apply_apply, printed.symm_apply_apply]
  exact sitePortRelabel_rotation input.val input.property.1 u slot

theorem rawTurnPortEquiv_rotation
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput)
    (position : RowPort (rawCode P u R input).right) :
    rawTurnPortEquiv P u R input
        (rotateRowPorts (rawCode P u R input).right position) =
      cableTurnRotation input.val input.property.1 u
        (rawTurnPortEquiv P u R input position) := by
  let printed := printedRowPortEquiv R.turnLabel.val
    (turnRowEdgeEquiv input.val input.property.1 u)
  obtain ⟨slot, rfl⟩ := printed.surjective position
  change rawTurnPortEquiv P u R input
      (rotateRowPorts (rowsFromEquiv R.turnLabel.val
        (turnRowEdgeEquiv input.val input.property.1 u))
          (printed slot)) =
    cableTurnRotation input.val input.property.1 u
      (rawTurnPortEquiv P u R input (printed slot))
  rw [printedRowPortEquiv_rotation]
  change turnPortRelabel input.val input.property.1 u
      (printed.symm (printed (slot.1, finRotate 2 slot.2))) =
    cableTurnRotation input.val input.property.1 u
      (turnPortRelabel input.val input.property.1 u
        (printed.symm (printed slot)))
  rw [printed.symm_apply_apply, printed.symm_apply_apply]
  exact turnPortRelabel_rotation input.val input.property.1 u slot

end Undec.Core.Holant.Problem.PottsMedial
