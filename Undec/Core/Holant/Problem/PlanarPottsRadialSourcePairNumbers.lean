module

public import Undec.Core.Holant.Problem.PlanarPottsRadialIndexedLeafPairSize
public import Undec.Core.Holant.Problem.PlanarPottsRadialRepresentativeList
public import Mathlib.Tactic

/-!
# Arithmetic source-indexed radial leaf numbers

Each selected tile leaf has one explicit block offset and local side
offset. The source pairing chooses the smaller dart's tile, while the
source rotation chooses the right endpoint of the next dart.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

/-- The source edge containing a dart, selected by its smaller endpoint. -/
noncomputable def radialDartRepresentative
    (code : MapCode) (hwell : code.WellFormed)
    (dart : Fin code.dartCount) : RadialEdgeRepresentative code :=
  ((FinitePairing.boolProdLowerEndpointEquiv code.pairing
    hwell.2.1 hwell.2.2).symm dart).2

/-- Whether the dart is the larger endpoint of its source edge. -/
noncomputable def radialDartIsLarger
    (code : MapCode) (hwell : code.WellFormed)
    (dart : Fin code.dartCount) : Bool :=
  ((FinitePairing.boolProdLowerEndpointEquiv code.pairing
    hwell.2.1 hwell.2.2).symm dart).1

theorem radialDartRepresentative_val
    (code : MapCode) (hwell : code.WellFormed)
    (dart : Fin code.dartCount) :
    (radialDartRepresentative code hwell dart).val.val =
      min dart.val (code.pairing dart).val := by
  by_cases hsmall : dart < code.pairing dart
  · simp [radialDartRepresentative,
      FinitePairing.boolProdLowerEndpointEquiv, hsmall,
      Nat.min_eq_left (Nat.le_of_lt hsmall)]
  · have hlarge : code.pairing dart < dart := by
      have hne := hwell.2.2 dart
      omega
    simp [radialDartRepresentative,
      FinitePairing.boolProdLowerEndpointEquiv, hsmall,
      Nat.min_eq_right (Nat.le_of_lt hlarge)]

theorem radialDartIsLarger_eq
    (code : MapCode) (hwell : code.WellFormed)
    (dart : Fin code.dartCount) :
    radialDartIsLarger code hwell dart =
      decide (¬ dart < code.pairing dart) := by
  by_cases hsmall : dart < code.pairing dart
  · simp [radialDartIsLarger,
      FinitePairing.boolProdLowerEndpointEquiv, hsmall]
  · simp [radialDartIsLarger,
      FinitePairing.boolProdLowerEndpointEquiv, hsmall]

/-- Every source port's numbered tile leaf is the tile block plus its
explicit local side and width-index offsets. -/
theorem radialSourceIndexedLeaf_val
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (dart : Fin code.dartCount) (index : Fin k) (side : Bool) :
    (radialSourceIndexedLeaf code hwell k hk ((dart, index), side)).val =
      (radialRepresentativeNumbering code hwell
        (radialDartRepresentative code hwell dart)).val *
          RadialTileDartCount k +
        3 * RadialVertexDartCount k +
        (radialPhysicalSide
          (radialDartIsLarger code hwell dart, side)).val * k +
        index.val := by
  change (radialIndexedTilePortLeaf code hwell k hk
    (radialIndexedTilePortEquiv code hwell k ((dart, index), side))).val = _
  rw [radialIndexedTilePortLeaf_val]
  simp only [radialIndexedTilePortEquiv, Equiv.coe_fn_mk,
    radialDartRepresentative, radialDartIsLarger,
    radialPhysicalSideEquiv]
  ring

/-- The first and second numeric endpoints of one source rotation
join are given by the same block-offset formula. -/
theorem radialIndexedLeafPair_values
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (site : Fin code.dartCount × Fin k) :
    ((radialIndexedLeafPair code hwell k hk site).1.val,
      (radialIndexedLeafPair code hwell k hk site).2.val) =
      ((radialRepresentativeNumbering code hwell
          (radialDartRepresentative code hwell site.1)).val *
          RadialTileDartCount k +
        3 * RadialVertexDartCount k +
        (radialPhysicalSide
          (radialDartIsLarger code hwell site.1, false)).val * k +
        site.2.val,
       (radialRepresentativeNumbering code hwell
          (radialDartRepresentative code hwell
            (code.rotation site.1))).val *
          RadialTileDartCount k +
        3 * RadialVertexDartCount k +
        (radialPhysicalSide
          (radialDartIsLarger code hwell
            (code.rotation site.1), true)).val * k +
        site.2.val) := by
  simp only [radialIndexedLeafPair]
  rw [radialSourceIndexedLeaf_val code hwell k hk site.1 site.2 false,
    radialSourceIndexedLeaf_val code hwell k hk
      (code.rotation site.1) site.2 true]

end Undec.Core.Holant.Problem
