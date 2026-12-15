module

public import Undec.Core.Holant.Problem.PottsMedialCableColour
public import Undec.Core.Holant.Problem.PottsMedialStateFactorization

/-!
# Physical medial value as the local matrix contraction

The raw bipartite code has actual equality turns and actual site
signatures. Its finite Holant sum is reindexed to one cable label per
source dart, then to the local I+δe product.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PottsMedial

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.FinitePairing
open Undec.Core.Holant.Statement
open Undec.Core.Holant.TwoUnitPlane
open scoped Classical BigOperators

noncomputable local instance (code : MapCode) :
    Fintype (LowerEndpoint code.pairing) := by
  change Fintype
    {dart : Fin code.dartCount // dart < code.pairing dart}
  infer_instance

/-- The semantic row numbering placed in the actual left row list. -/
noncomputable def siteRowEquiv
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput) :
    LowerEndpoint input.val.pairing ≃
      Fin (rawCode P u R input).left.length :=
  (siteRowNumbering input.val input.property.1).trans
    (finCongr (rawCode_left_length P u R input).symm)

@[simp] theorem siteRowEquiv_eq_index
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput)
    (representative : LowerEndpoint input.val.pairing) :
    siteRowEquiv P u R input representative =
      rowsFromEquivIndex R.siteLabel.val
        (siteRowEdgeEquiv input.val input.property.1 u)
        (siteRowNumbering input.val input.property.1
          representative) := by
  apply Fin.ext
  rfl

/-- Reindexing actual site rows by source edges gives the proved
local matrix product after equality-turn collapse. -/
theorem rawCode_leftProduct_eq_matrixProduct
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput)
    (colours : Fin (input.val.dartCount * u) → Fin d) :
    ((rawCode P u R input).left.map
      (rowValue P.palette.left
        (edgeColourOfTurns input u colours))).prod =
    ∏ representative : LowerEndpoint input.val.pairing,
      matrixValue (F := P.K) (X := Fin u → Fin d)
        (1, (d : P.K) ^ u)
        (pottsMedialEdgeRow input
          (turnColoursToCableLabel input u colours)
          representative.val)
        (pottsMedialEdgeColumn input
          (turnColoursToCableLabel input u colours)
          representative.val) := by
  change ((rowsFromEquiv R.siteLabel.val
    (siteRowEdgeEquiv input.val input.property.1 u)).map
      (rowValue P.palette.left
        (edgeColourOfTurns input u colours))).prod = _
  rw [← Fin.prod_univ_fun_getElem]
  calc
    (∏ row : Fin (rawCode P u R input).left.length,
      rowValue P.palette.left
        (edgeColourOfTurns input u colours)
        ((rawCode P u R input).left.get row)) =
      ∏ representative : LowerEndpoint input.val.pairing,
        rowValue P.palette.left
          (edgeColourOfTurns input u colours)
          ((rawCode P u R input).left.get
            (siteRowEquiv P u R input representative)) := by
      exact (Equiv.prod_comp (siteRowEquiv P u R input)
        (fun row =>
          rowValue P.palette.left
            (edgeColourOfTurns input u colours)
            ((rawCode P u R input).left.get row))).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro representative _
      rw [siteRowEquiv_eq_index]
      exact siteRowValue_eq_edgePencil P u R input
        colours representative

/-- Turn-row colour functions and source-dart cable labels are the
same finite assignment space with different indexing. -/
noncomputable def turnColoursCableEquiv
    {d : ℕ} (input : PlanarPottsInput) (u : ℕ) :
    (Fin (input.val.dartCount * u) → Fin d) ≃
      (Fin input.val.dartCount → Fin u → Fin d) where
  toFun := turnColoursToCableLabel input u
  invFun label index :=
    label (finProdFinEquiv.symm index).1
      (finProdFinEquiv.symm index).2
  left_inv colours := by
    funext index
    simpa [turnColoursToCableLabel] using
      congrArg colours
        ((finProdFinEquiv
          (m := input.val.dartCount) (n := u)).apply_symm_apply index)
  right_inv label := by
    funext dart strand
    simp [turnColoursToCableLabel]

/-- Under actual site and equality-turn palette entries, the raw
Holant value is exactly the local medial matrix contraction. -/
theorem rawCode_holant_eq_siteContraction
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput) :
    holant P.palette (rawCode P u R input) =
      Undec.Core.Holant.Problem.pottsMedialSiteContraction
        P.K d u input := by
  classical
  calc
    _ = ∑ colours : Fin (input.val.dartCount * u) → Fin d,
          ∏ representative : LowerEndpoint input.val.pairing,
            matrixValue (F := P.K) (X := Fin u → Fin d)
              (1, (d : P.K) ^ u)
              (pottsMedialEdgeRow input
                (turnColoursToCableLabel input u colours)
                representative.val)
              (pottsMedialEdgeColumn input
                (turnColoursToCableLabel input u colours)
                representative.val) := by
        rw [rawCode_holant_eq_turnColourSum]
        apply Finset.sum_congr rfl
        intro colours _
        exact rawCode_leftProduct_eq_matrixProduct
          P u R input colours
    _ = ∑ label :
          Fin input.val.dartCount → Fin u → Fin d,
          ∏ representative : LowerEndpoint input.val.pairing,
            matrixValue (F := P.K) (X := Fin u → Fin d)
              (1, (d : P.K) ^ u)
              (pottsMedialEdgeRow input label
                representative.val)
              (pottsMedialEdgeColumn input label
                representative.val) := by
        exact Equiv.sum_comp
          (turnColoursCableEquiv input u)
          (fun label =>
            ∏ representative : LowerEndpoint input.val.pairing,
              matrixValue (F := P.K) (X := Fin u → Fin d)
                (1, (d : P.K) ^ u)
                (pottsMedialEdgeRow input label
                  representative.val)
                (pottsMedialEdgeColumn input label
                  representative.val))
    _ = _ := by
      unfold Undec.Core.Holant.Problem.pottsMedialSiteContraction
      apply Finset.sum_congr rfl
      intro label _
      have hsubtype :
          (∏ representative ∈
            Undec.Core.Holant.Problem.planarPottsEdgeRepresentatives
              input.val,
              matrixValue (F := P.K) (X := Fin u → Fin d)
                (1, (d : P.K) ^ u)
                (pottsMedialEdgeRow input label representative)
                (pottsMedialEdgeColumn input label
                  representative)) =
          ∏ representative : LowerEndpoint input.val.pairing,
            matrixValue (F := P.K) (X := Fin u → Fin d)
              (1, (d : P.K) ^ u)
              (pottsMedialEdgeRow input label
                representative.val)
              (pottsMedialEdgeColumn input label
                representative.val) := by
        apply Finset.prod_subtype
        intro representative
        simp [Undec.Core.Holant.Problem.planarPottsEdgeRepresentatives]
      exact hsubtype.symm

/-- The actual medial raw code satisfies the cross-multiplied fixed
Potts point equation. No division or hidden free-circle factor is
used in this identity. -/
theorem rawCode_holant_eq_pottsPoint
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput) :
    ((d : P.K) ^ u) ^ input.val.vertexCount *
        holant P.palette (rawCode P u R input) =
      ((d : P.K) ^ u) ^ input.val.edgeCount *
        Undec.Core.Holant.Problem.planarPottsQPointValue
          P.K (d ^ (2 * u)) 1 input := by
  rw [rawCode_holant_eq_siteContraction]
  exact Undec.Core.Holant.Problem.pottsMedialSiteContraction_eq_pottsPoint
    P.K d u input

end Undec.Core.Holant.Problem.PottsMedial
