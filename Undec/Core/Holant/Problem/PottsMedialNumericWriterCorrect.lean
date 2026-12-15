module

public import Undec.Core.Holant.Problem.PottsMedialNumericWriterSpec
public import Undec.Core.Holant.Problem.PottsMedialSortedSiteRows
public import Mathlib.Tactic

/-!
# Numeric writer correspondence with the typed medial code

The total source-table printer is compared against the exact ordered
rows of the physical medial code. The four site blocks and the two turn
ports are checked at their original types before erasing edge bounds.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PottsMedial

open Undec.Core.Holant.Source
open Undec.Core.Holant.Statement

private theorem finRange_mul_blocks
    {α : Type*} (m u : ℕ) (f : Fin (m * u) → α) :
    (List.finRange (m * u)).map f =
      (List.finRange m).flatMap fun side =>
        (List.finRange u).map fun strand =>
          f (finProdFinEquiv (side, strand)) := by
  rw [← List.ofFn_eq_map, List.ofFn_mul]
  simp only [List.flatten_eq_flatMap, List.ofFn_eq_map,
    List.flatMap_map]
  apply List.flatMap_congr
  intro side hside
  apply List.map_congr_left
  intro strand hstrand
  have hindex :
      (⟨side.val * u + strand.val, by
        have hs := side.isLt
        have hi := strand.isLt
        nlinarith [Nat.mul_le_mul_right u
          (Nat.succ_le_of_lt hs)]⟩ : Fin (m * u)) =
      finProdFinEquiv (side, strand) := by
    apply Fin.ext
    simp only [finProdFinEquiv_apply_val]
    ring
  simp [hindex]

private theorem range_map_eq_finRange_map
    {α : Type*} (u : ℕ) (f : ℕ → α) :
    (List.range u).map f =
      (List.finRange u).map (fun index => f index.val) := by
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  rfl

theorem numericSitePorts_eq_typed
    (input : PlanarPottsInput) (u : ℕ)
    (representative : Undec.Core.Holant.Source.FinitePairing.LowerEndpoint
      input.val.pairing) :
    numericSitePorts (Potts.numericPottsTables input) u
        representative.val.val =
      (List.finRange (4 * u)).map fun port =>
        (siteRowEdgeEquiv input.val input.property.1 u
          (siteRowNumbering input.val input.property.1
            representative, port)).val := by
  rw [finRange_mul_blocks]
  have hfour : List.finRange 4 =
      [(0 : Fin 4), 1, 2, 3] := by decide
  rw [hfour]
  simp only [List.flatMap_cons,
    List.flatMap_nil]
  simp [numericSitePorts, numericReversedStrand,
    siteRowEdgeEquiv_side0_val, siteRowEdgeEquiv_side1_val,
    siteRowEdgeEquiv_side2_val, siteRowEdgeEquiv_side3_val,
    Potts.numericPairedDart_map]
  simp only [range_map_eq_finRange_map]
  simp [Nat.sub_sub, Nat.add_comm]

theorem numericTurnPorts_eq_typed
    (input : PlanarPottsInput) (u : ℕ)
    (dart : Fin input.val.dartCount) (strand : Fin u) :
    numericTurnPorts (Potts.numericPottsTables input) u
        dart.val strand.val =
      (List.finRange 2).map fun port =>
        (turnRowEdgeEquiv input.val input.property.1 u
          (finProdFinEquiv (dart, strand), port)).val := by
  have htwo : List.finRange 2 = [(0 : Fin 2), 1] := by decide
  rw [htwo]
  simp [numericTurnPorts, turnRowEdgeEquiv_left_val,
    turnRowEdgeEquiv_right_val, Potts.numericPreviousDart_map]

theorem numericSiteDarts_eq_scan
    (input : PlanarPottsInput) :
    numericSiteDarts (Potts.numericPottsTables input) =
      ((List.finRange input.val.dartCount).filter
        (fun dart => decide
          (dart < input.val.pairing dart))).map Fin.val := by
  simp [numericSiteDarts, ← List.map_coe_finRange_eq_range,
    List.filter_map]
  congr 1
  apply List.filter_congr
  intro dart _
  simp [Potts.numericPairedDart_map]

theorem numericSiteDarts_eq_rowOrder
    (input : PlanarPottsInput) :
    numericSiteDarts (Potts.numericPottsTables input) =
      (List.finRange input.val.edgeCount).map fun row =>
        ((siteRowNumbering input.val input.property.1).symm
          row).val.val := by
  rw [numericSiteDarts_eq_scan]
  rw [siteRowLowerList_eq_scan input.val input.property.1]
  simp [List.ofFn_eq_map]

theorem numericSiteRows_eq_typed
    (input : PlanarPottsInput) (u siteLabel : ℕ) :
    (numericSiteDarts (Potts.numericPottsTables input)).map
        (numericSiteRow (Potts.numericPottsTables input) u siteLabel) =
      (rowsFromEquiv siteLabel
        (siteRowEdgeEquiv input.val input.property.1 u)).map
          Row.toNumeric := by
  rw [numericSiteDarts_eq_rowOrder]
  simp only [rowsFromEquiv, List.map_map]
  apply List.map_congr_left
  intro row _
  simp [numericSiteRow, Row.toNumeric,
    numericSitePorts_eq_typed input u
      ((siteRowNumbering input.val input.property.1).symm row)]

theorem numericTurnRows_eq_typed
    (input : PlanarPottsInput) (u turnLabel : ℕ) :
    ((List.range input.val.dartCount).flatMap fun dart =>
      (List.range u).map
        (numericTurnRow (Potts.numericPottsTables input) u
          turnLabel dart)) =
      (rowsFromEquiv turnLabel
        (turnRowEdgeEquiv input.val input.property.1 u)).map
          Row.toNumeric := by
  simp only [rowsFromEquiv, List.map_map]
  rw [finRange_mul_blocks]
  have hrange : List.range input.val.dartCount =
      (List.finRange input.val.dartCount).map Fin.val := by
    exact (List.map_coe_finRange_eq_range).symm
  rw [hrange]
  simp only [List.flatMap_map]
  apply List.flatMap_congr
  intro dart _
  rw [show List.range u = (List.finRange u).map Fin.val from
    (List.map_coe_finRange_eq_range).symm]
  simp only [List.map_map]
  apply List.map_congr_left
  intro strand _
  simp [numericTurnRow, Row.toNumeric,
    numericTurnPorts_eq_typed input u dart strand]

/-- The total source-table specification prints exactly the physical
medial raw code, including the sorted row order and both reversed
successor blocks. -/
theorem numericMedialCode_eq_rawCode_toNumeric
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput) :
    numericMedialCode (Potts.numericPottsTables input)
        u R.siteLabel.val R.turnLabel.val =
      (rawCode P u R input).toNumeric := by
  simp only [numericMedialCode,
    Potts.numericPottsTables_rotation_length,
    rawCode, RawCode.toNumeric]
  rw [numericSiteRows_eq_typed,
    numericTurnRows_eq_typed]
  congr 1
  ring

end Undec.Core.Holant.Problem.PottsMedial
