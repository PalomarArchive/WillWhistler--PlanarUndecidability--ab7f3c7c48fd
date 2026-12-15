module

public import Undec.Core.Holant.Problem.PlanarPottsRadialSourcePairEntryProgram
public import Undec.Core.Holant.Complexity.Structured.FramedListCartesian
public import Undec.Core.Holant.Complexity.Structured.UnaryRange
public import Undec.Core.Holant.Complexity.Structured.UnaryBoundedConversion
public import Mathlib.Data.List.OfFn

/-!
# Source-paid radial leaf-pair list

The physical map source pays for the dart range, and the unary width
pays for each port row. The retained source feeds the exact pair-entry
client once for each dart and width index in row-major order.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "U" => unaryNatBitEncoding
local notation "NL" => listBitEncoding N
local notation "Site" => prodBitEncoding N N
local notation "Source" =>
  prodBitEncoding pottsInputBitEncoding U

/-- A standard-TM2 prints the exact source rotation's numbered radial
leaf-pair list from a certified source and unary width. -/
noncomputable def radialSourceLeafPairNumbersProgram :
    Program (PlanarPottsInput × ℕ) (List (ℕ × ℕ))
      Source (listBitEncoding Site) :=
  let sourceInput := projectFirst pottsInputBitEncoding U
  let sourceWidth := projectSecond pottsInputBitEncoding U
  let sourceRotationRow := (projectFirst NL NL).comp
    (pottsBitizedSourceTablesProgram.comp sourceInput)
  let sourceDartRange := unaryRange.comp ((framedListLengthUnary N).comp sourceRotationRow)
  let sourceWidthRange := unaryRange.comp sourceWidth
  let sourceSites := (cartesianFramedList N N).comp
    (sourceDartRange.fanout sourceWidthRange)
  (retainedWordRow radialSourcePairEntryProgram).comp
    ((Program.identity Source).fanout sourceSites)

private theorem ofFn_finProd_cartesian
    {α : Type*} (n k : ℕ) (f : Fin n × Fin k → α) :
    List.ofFn (fun z : Fin (n * k) =>
      f (finProdFinEquiv.symm z)) =
    (List.finRange n).flatMap fun d =>
      (List.finRange k).map fun i => f (d, i) := by
  rw [List.ofFn_mul]
  simp only [List.flatten_eq_flatMap, List.ofFn_eq_map,
    List.flatMap_map]
  apply List.flatMap_congr
  intro d hd
  apply List.map_congr_left
  intro i hi
  have hindex :
      (⟨d.val * k + i.val, by
        have hd' := d.isLt
        have hi' := i.isLt
        nlinarith [Nat.mul_le_mul_right k (Nat.succ_le_of_lt hd')]⟩ :
          Fin (n * k)) =
      finProdFinEquiv (d, i) := by
    apply Fin.ext
    simp only [finProdFinEquiv_apply_val]
    ring
  simp [hindex]

private theorem range_eq_map_finRange (n : ℕ) :
    List.range n = (List.finRange n).map Fin.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.finRange_succ_last,
        List.map_append]
      simp only [List.map_map, List.map_singleton]
      simp only [Function.comp_def, Fin.val_castSucc, Fin.val_last]
      rw [← ih]

theorem radialSourceLeafPairNumbersProgram_run
    (source : PlanarPottsInput) (k : ℕ) :
    radialSourceLeafPairNumbersProgram.run (source, k) =
    (List.range source.val.dartCount).flatMap fun dart =>
      (List.range k).map fun index =>
        radialSourcePairEntryProgram.run
          ((source, k), (dart, index)) := by
  simp [radialSourceLeafPairNumbersProgram, Potts.numericPottsTables,
    List.map_flatMap, List.map_map, Function.comp_def]

/-- The whole physically printed list is exactly the semantic list
used by the source-indexed radial leaf joins. -/
theorem radialSourceLeafPairNumbersProgram_correct
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k) :
    radialSourceLeafPairNumbersProgram.run (source, k) =
      radialIndexedLeafPairNumbers source.val source.property.1 k hk := by
  rw [radialSourceLeafPairNumbersProgram_run]
  let hwell : source.val.WellFormed := source.property.1
  change _ = radialIndexedLeafPairNumbers source.val hwell k hk
  simp only [radialIndexedLeafPairNumbers,
    radialIndexedLeafPairs, List.map_ofFn, Function.comp_def]
  change _ = List.ofFn (fun z : Fin (source.val.dartCount * k) =>
    (fun site : Fin source.val.dartCount × Fin k =>
      ((radialIndexedLeafPair source.val hwell k hk site).1.val,
        (radialIndexedLeafPair source.val hwell k hk site).2.val))
        (finProdFinEquiv.symm z))
  rw [ofFn_finProd_cartesian source.val.dartCount k
    (fun site : Fin source.val.dartCount × Fin k =>
      ((radialIndexedLeafPair source.val hwell k hk site).1.val,
        (radialIndexedLeafPair source.val hwell k hk site).2.val))]
  rw [range_eq_map_finRange source.val.dartCount,
    range_eq_map_finRange k]
  simp only [List.flatMap_map, List.map_map, Function.comp_def]
  apply List.flatMap_congr
  intro dart hdart
  apply List.map_congr_left
  intro index hindex
  exact radialSourcePairEntryProgram_correct source k hk dart index

theorem radialSourceLeafPairNumbersProgram_zero
    (source : PlanarPottsInput) :
    radialSourceLeafPairNumbersProgram.run (source, 0) = [] := by
  simp [radialSourceLeafPairNumbersProgram_run]

/-- The physical row has one pair per source dart and width index. -/
theorem radialSourceLeafPairNumbersProgram_length
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k) :
    (radialSourceLeafPairNumbersProgram.run (source, k)).length =
      source.val.dartCount * k := by
  rw [radialSourceLeafPairNumbersProgram_correct source k hk]
  exact radialIndexedLeafPairNumbers_length
    source.val source.property.1 k hk

/-- The framed pair list has the source-paid numeric bound established
for its semantic source-indexed matching. -/
theorem radialSourceLeafPairNumbersProgram_size_le
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k) :
    (listBitEncoding Site).size
      (radialSourceLeafPairNumbersProgram.run (source, k)) ≤
      2 * ((source.val.dartCount * k) *
        (3 * (source.val.edgeCount * RadialTileDartCount k) + 2) + 1) := by
  rw [radialSourceLeafPairNumbersProgram_correct source k hk]
  exact radialIndexedLeafPairNumbers_size_le
    source.val source.property.1 k hk

theorem radialSourceLeafPairNumbersProgram_polytime :
    Undec.Core.Holant.Complexity.PolytimeComputable
      Source (listBitEncoding Site)
      radialSourceLeafPairNumbersProgram.run :=
  radialSourceLeafPairNumbersProgram.polytime

end Undec.Core.Holant.Problem
