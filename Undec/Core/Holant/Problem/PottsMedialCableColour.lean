module

public import Undec.Core.Holant.Problem.PottsMedialSiteRowValue

/-!
# Cable labels at physical medial ports

A colour for each equality-turn row is the same data as a width-u
label on every source dart. This file checks the numeric edge lookup
at each site cable port.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PottsMedial

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.FinitePairing
open Undec.Core.Holant.Statement
open Undec.Core.Holant.TwoUnitPlane

/-- Reindex turn colours as a width-u label on each source dart. -/
noncomputable def turnColoursToCableLabel
    {d : ℕ} (input : PlanarPottsInput) (u : ℕ)
    (colours : Fin (input.val.dartCount * u) → Fin d) :
    Fin input.val.dartCount → Fin u → Fin d :=
  fun dart strand => colours (finProdFinEquiv (dart, strand))

/-- The edge colour of a physical site incidence is the cable label
on that incidence's source dart and strand. -/
theorem edgeColourOfTurns_cablePort
    {d : ℕ} (input : PlanarPottsInput) (u : ℕ)
    (colours : Fin (input.val.dartCount * u) → Fin d)
    (port : CablePort input.val u) :
    edgeColourOfTurns input u colours
        (cableEdgeEquiv input.val u port) =
      Undec.Core.Holant.Problem.pottsMedialPortCableValue
        input.val (turnColoursToCableLabel input u colours)
        port := by
  rcases port with ⟨⟨dart, role⟩, strand⟩
  cases role <;>
    simp [edgeColourOfTurns, turnRowEdgeEquiv,
      turnNumericEdgeEquiv, turnCablePortEquiv,
      cableEdgeEquiv, turnColoursToCableLabel,
      Undec.Core.Holant.Problem.pottsMedialPortCableValue,
      MapCode.rotationPermutation_apply]

/-- A physical left-site row, after the equality turns are collapsed,
reads the exact local `I+δe` matrix entry for its source edge. -/
theorem siteRowValue_eq_edgePencil
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput)
    (colours : Fin (input.val.dartCount * u) → Fin d)
    (representative : LowerEndpoint input.val.pairing) :
    rowValue P.palette.left
        (edgeColourOfTurns input u colours)
        ((rawCode P u R input).left.get
          (rowsFromEquivIndex R.siteLabel.val
            (siteRowEdgeEquiv input.val input.property.1 u)
            (siteRowNumbering input.val input.property.1 representative))) =
      matrixValue (F := P.K) (X := Fin u → Fin d)
        (1, (d : P.K) ^ u)
        (pottsMedialEdgeRow input
          (turnColoursToCableLabel input u colours)
          representative.val)
        (pottsMedialEdgeColumn input
          (turnColoursToCableLabel input u colours)
          representative.val) := by
  have hassignment :
      (fun port : Fin (4 * u) =>
        edgeColourOfTurns input u colours
          (siteRowEdgeEquiv input.val input.property.1 u
            (siteRowNumbering input.val input.property.1
              representative, port))) =
      Undec.Core.Holant.Problem.pottsNumericSiteAssignment
        input.val input.property.1 representative
        (turnColoursToCableLabel input u colours) := by
    funext port
    have hsite :
        siteRowEdgeEquiv input.val input.property.1 u
            (siteRowNumbering input.val input.property.1
              representative, port) =
          cableEdgeEquiv input.val u
            (siteCablePortEquiv input.val input.property.1 u
              (representative, port)) := by
      simp [siteRowEdgeEquiv, siteNumericEdgeEquiv]
    rw [hsite, edgeColourOfTurns_cablePort]
    rfl
  calc
    _ = pottsReversedSiteTensor (K := P.K) d u
          (fun port =>
            edgeColourOfTurns input u colours
              (siteRowEdgeEquiv input.val input.property.1 u
                (siteRowNumbering input.val input.property.1
                  representative, port))) :=
        siteRowValue_eq P u R input
          (edgeColourOfTurns input u colours)
          (siteRowNumbering input.val input.property.1
            representative)
    _ = _ := by
      rw [hassignment]
      exact Undec.Core.Holant.Problem.pottsNumericSiteTensor_eq_edgePencil
        d u input representative
          (turnColoursToCableLabel input u colours)

end Undec.Core.Holant.Problem.PottsMedial
