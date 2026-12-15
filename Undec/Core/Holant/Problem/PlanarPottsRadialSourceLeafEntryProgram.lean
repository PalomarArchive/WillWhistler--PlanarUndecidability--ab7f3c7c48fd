module

public import Undec.Core.Holant.Problem.PlanarPottsRadialLeafNumberProgram
public import Undec.Core.Holant.Bridge.PottsCanonicalGraphEdgeRepresentativesProgram
public import Undec.Core.Holant.Complexity.Structured.FramedListFirstIndex
public import Undec.Core.Holant.Complexity.Structured.FramedListSelect
public import Undec.Core.Holant.Complexity.Structured.Conditional
public import Undec.Core.Holant.Complexity.Structured.Finite
public import Mathlib.Tactic

/-!
# Source-paid numbered radial leaf entry

The source's pairing row supplies the smaller dart of its edge. A
physical first-index scan through all smaller darts supplies that
edge's tile number. The source rotation is used by the pair client,
not by this single endpoint client.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "U" => unaryNatBitEncoding
local notation "NL" => listBitEncoding N
local notation "NN" => prodBitEncoding N N
local notation "Site" => prodBitEncoding NN boolBitEncoding
local notation "Source" => prodBitEncoding pottsInputBitEncoding U
local notation "Input" => prodBitEncoding Source Site

/-- A source-paid standard-TM2 obtains one exact local leaf number
from the public source graph, unary width, dart, index and side. -/
noncomputable def radialSourceLeafEntryProgram :
    Program ((PlanarPottsInput × ℕ) × ((ℕ × ℕ) × Bool))
      ℕ Input N :=
  let sourceWidth := projectFirst Source Site
  let site := projectSecond Source Site
  let dartIndex := (projectFirst NN boolBitEncoding).comp site
  let leafSource := (projectFirst pottsInputBitEncoding U).comp sourceWidth
  let leafWidth := (projectSecond pottsInputBitEncoding U).comp sourceWidth
  let leafDart := (projectFirst N N).comp dartIndex
  let leafIndex := (projectSecond N N).comp dartIndex
  let leafRight := (projectSecond NN boolBitEncoding).comp site
  let leafPairingRow := (projectSecond NL NL).comp
    (pottsBitizedSourceTablesProgram.comp leafSource)
  let leafPartner := (selectFramedListGetD N 0).comp
    (leafDart.fanout leafPairingRow)
  let leafSmaller := lessThan.comp (leafDart.fanout leafPartner)
  let leafLowerDart := (selectByBool N).comp
    (leafSmaller.fanout (leafDart.fanout leafPartner))
  let leafRepresentativeList := pottsCanonicalEdgeDartsProgram.comp leafSource
  let leafTile := (firstIndexFramedList N).comp
    (leafLowerDart.fanout leafRepresentativeList)
  let leafLarger :=
    (ofFiniteDomain boolBitEncoding boolBitEncoding (!·)).comp leafSmaller
  let leafSide := (ofFiniteDomain (prodBitEncoding boolBitEncoding boolBitEncoding)
    N (fun p => (radialPhysicalSide p).val)).comp (leafLarger.fanout leafRight)
  radialLeafNumberProgram.comp
    ((leafTile.fanout leafSide).fanout
      (leafIndex.fanout leafWidth))

theorem radialSourceLeafEntryProgram_run
    (source : PlanarPottsInput) (k dart index : ℕ) (side : Bool) :
    radialSourceLeafEntryProgram.run
      ((source, k), ((dart, index), side)) =
      radialLeafNumberProgram.run
        (((pottsCanonicalEdgeDartsProgram.run source).idxOf
            (min dart
              ((Potts.numericPottsTables source).2[dart]?.getD 0)),
          (radialPhysicalSide
            (decide (¬ dart <
              ((Potts.numericPottsTables source).2[dart]?.getD 0)),
              side)).val),
          (index, k)) := by
  simp [radialSourceLeafEntryProgram]
  by_cases hsmall : dart <
      ((Potts.numericPottsTables source).2[dart]?.getD 0)
  · have hnotle :
        ¬ ((Potts.numericPottsTables source).2[dart]?.getD 0) ≤ dart :=
      Nat.not_le.mpr hsmall
    simp [hsmall, hnotle, Nat.min_eq_left (Nat.le_of_lt hsmall)]
  · have hle :
        ((Potts.numericPottsTables source).2[dart]?.getD 0) ≤ dart :=
      Nat.le_of_not_gt hsmall
    simp [hsmall, hle]

/-- On a certified source dart and valid width position, the printed
number is the exact semantic leaf used by source-indexed gluing. -/
theorem radialSourceLeafEntryProgram_correct
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (dart : Fin source.val.dartCount) (index : Fin k)
    (side : Bool) :
    radialSourceLeafEntryProgram.run
        ((source, k), ((dart.val, index.val), side)) =
      (radialSourceIndexedLeaf source.val source.property.1
        k hk ((dart, index), side)).val := by
  have hpair :
      ((Potts.numericPottsTables source).2[dart.val]?.getD 0) =
        (source.val.pairing dart).val := by
    simp [Potts.numericPottsTables]
  have hrep := radialDartRepresentative_val
    source.val source.property.1 dart
  have hrank :
      (pottsCanonicalEdgeDartsProgram.run source).idxOf
        (min dart.val (source.val.pairing dart).val) =
      (radialRepresentativeNumbering source.val source.property.1
        (radialDartRepresentative source.val source.property.1 dart)).val := by
    rw [pottsCanonicalEdgeDartsProgram_correct, ← hrep]
    exact radialRepresentativeLowerList_idxOf
      source.val source.property.1
      (radialDartRepresentative source.val source.property.1 dart)
  have hlarger :
      decide (¬ dart.val < (source.val.pairing dart).val) =
        radialDartIsLarger source.val source.property.1 dart := by
    rw [radialDartIsLarger_eq]
    rfl
  rw [radialSourceLeafEntryProgram_run, hpair, hrank, hlarger]
  exact radialLeafNumberProgram_indexedPort
    source.val source.property.1 k hk
    (radialIndexedTilePortEquiv source.val source.property.1 k
      ((dart, index), side))

end Undec.Core.Holant.Problem
