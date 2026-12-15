module

public import Undec.Core.Holant.Problem.PlanarPottsRadialRedSiteEntryProgram
public import Undec.Core.Holant.Complexity.Structured.UnaryArithmetic
public import Undec.Core.Holant.Complexity.Structured.UnaryMultiplication
public import Undec.Core.Holant.Complexity.Structured.UnaryConversion
public import Undec.Core.Holant.Complexity.Structured.FramedListCartesian

/-!
# Source-paid radial red-site list

Unary width and tile count pay for their Cartesian index grid. The
fixed entry machine prints one numeric original dart per red edge,
in tile-major order.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "U" => unaryNatBitEncoding
local notation "NL" => listBitEncoding N
local notation "Pair" => prodBitEncoding N N
local notation "Source" => prodBitEncoding U U

/-- Unary number of red edges in one width-`k` tile. -/
noncomputable def radialRedEdgeCountUnaryProgram :
    Program ℕ ℕ U U := by
  let one : Program _ ℕ U U := constant U U 1
  let two : Program _ ℕ U U := constant U U 2
  let plusOne : Program _ ℕ U U :=
    addUnary.comp ((Program.identity U).fanout one)
  let twice : Program _ ℕ U U :=
    mulUnary.comp (two.fanout (Program.identity U))
  exact mulUnary.comp (twice.fanout plusOne)

@[simp] theorem radialRedEdgeCountUnaryProgram_run (k : ℕ) :
    radialRedEdgeCountUnaryProgram.run k =
      2 * k * (k + 1) := by
  simp [radialRedEdgeCountUnaryProgram]

/-- Unary ranges of tiles and red-edge positions, in tile-major
Cartesian order. -/
noncomputable def radialRedSiteIndexGridProgram :
    Program (ℕ × ℕ) (List (ℕ × ℕ))
      Source (listBitEncoding Pair) := by
  let width : Program _ ℕ Source U := projectFirst U U
  let count : Program _ ℕ Source U := projectSecond U U
  let tileRange : Program _ (List ℕ) Source NL :=
    unaryRange.comp count
  let redRange : Program _ (List ℕ) Source NL :=
    unaryRange.comp (radialRedEdgeCountUnaryProgram.comp width)
  exact (cartesianFramedList N N).comp
    (tileRange.fanout redRange)

@[simp] theorem radialRedSiteIndexGridProgram_run
    (k count : ℕ) :
    radialRedSiteIndexGridProgram.run (k, count) =
      (List.range count).flatMap fun tile =>
        (List.range (2 * k * (k + 1))).map fun red =>
          (tile, red) := by
  simp [radialRedSiteIndexGridProgram]

/-- Standard-TM2 numeric list of one original dart per red edge of
all repeated width-`k` tiles. -/
noncomputable def radialRepeatedRedSiteListProgram :
    Program (ℕ × ℕ) (List ℕ) Source NL :=
  let source := projectFirst Source Pair
  let pair := projectSecond Source Pair
  let width := (projectFirst U U).comp source
  let tile := (projectFirst N N).comp pair
  let red := (projectSecond N N).comp pair
  let radialRedSiteEntryFromWidth := radialRedSiteEntryProgram.comp
    (((unaryToBinary.comp width).fanout tile).fanout red)
  (retainedWordRow radialRedSiteEntryFromWidth).comp
    ((Program.identity Source).fanout radialRedSiteIndexGridProgram)

@[simp] theorem radialRepeatedRedSiteListProgram_run
    (k count : ℕ) :
    radialRepeatedRedSiteListProgram.run (k, count) =
      ((List.range count).flatMap fun tile =>
        (List.range (2 * k * (k + 1))).map fun red =>
          (tile, red)).map fun pair =>
            radialRedSiteEntryNumber k pair.1 pair.2 := by
  simp [radialRepeatedRedSiteListProgram]

private theorem redSiteOfFn_cartesian
    {α : Type*} (n r : ℕ) (f : Fin n × Fin r → α) :
    List.ofFn (fun index : Fin (n * r) =>
      f (finProdFinEquiv.symm index)) =
    (List.finRange n).flatMap fun tile =>
      (List.finRange r).map fun red => f (tile, red) := by
  rw [List.ofFn_mul]
  simp only [List.flatten_eq_flatMap, List.ofFn_eq_map,
    List.flatMap_map]
  apply List.flatMap_congr
  intro tile htile
  apply List.map_congr_left
  intro red hred
  have hindex :
      (⟨tile.val * r + red.val, by
        have ht := tile.isLt
        have hr := red.isLt
        nlinarith [Nat.mul_le_mul_right r
          (Nat.succ_le_of_lt ht)]⟩ : Fin (n * r)) =
      finProdFinEquiv (tile, red) := by
    apply Fin.ext
    simp only [finProdFinEquiv_apply_val]
    ring
  simp [hindex]

private theorem redSiteRange_eq_map_finRange (n : ℕ) :
    List.range n = (List.finRange n).map Fin.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.finRange_succ_last,
        List.map_append]
      simp only [List.map_map, List.map_singleton]
      simp only [Function.comp_def, Fin.val_castSucc, Fin.val_last]
      rw [← ih]

/-- The physical numeric list is exactly the chosen representative
list of the certified repeated radial map. -/
theorem radialRepeatedRedSiteListProgram_correct
    (k : ℕ) (hk : 0 < k) (count : ℕ) :
    radialRepeatedRedSiteListProgram.run (k, count) =
      (radialRepeatedRedEdgeNumericSiteList k hk count).map Fin.val := by
  have hredCount :
      4 * k + RadialRedSiteDartCount k =
        2 * k * (k + 1) := by
    dsimp [RadialRedSiteDartCount]
    have hsub : k - 1 + 1 = k := by omega
    nlinarith
  rw [radialRepeatedRedSiteListProgram_run,
    redSiteRange_eq_map_finRange count,
    ← hredCount]
  unfold radialRepeatedRedEdgeNumericSiteList
  change _ = List.map Fin.val
    (List.ofFn (fun index :
      Fin (count * (4 * k + RadialRedSiteDartCount k)) =>
      radialRepeatedRedEdgeNumericSiteAt k hk count
        (finProdFinEquiv.symm index).1
        (finProdFinEquiv.symm index).2))
  rw [redSiteOfFn_cartesian count
    (4 * k + RadialRedSiteDartCount k)
    (fun pair => radialRepeatedRedEdgeNumericSiteAt
      k hk count pair.1 pair.2)]
  rw [redSiteRange_eq_map_finRange
    (4 * k + RadialRedSiteDartCount k)]
  simp only [List.map_flatMap, List.flatMap_map,
    List.map_map, Function.comp_def]
  apply List.flatMap_congr
  intro tile htile
  apply List.map_congr_left
  intro red hred
  rw [radialRepeatedRedEdgeNumericSiteAt_val,
    radialTileDartCount_eq k hk]
  unfold radialRedSiteEntryNumber
  ring

/-- Standard-TM2 schedule repeating each red site by a unary supplied
subdivision count. -/
noncomputable def radialRedSubdivisionSitesProgram :
    Program ((ℕ × ℕ) × ℕ) (List ℕ)
      (prodBitEncoding Source U) NL := by
  let source : Program _ (ℕ × ℕ)
      (prodBitEncoding Source U) Source :=
    projectFirst Source U
  let extra : Program _ ℕ
      (prodBitEncoding Source U) U :=
    projectSecond Source U
  let sites : Program _ (List ℕ)
      (prodBitEncoding Source U) NL :=
    radialRepeatedRedSiteListProgram.comp source
  let count := projectFirst U N
  let site := projectSecond U N
  let singleton := (singletonFramedList N).comp site
  let repeatRadialRedSite := (repeatFramedListByUnary N).comp (singleton.fanout count)
  exact (flattenFramedList N).comp
    ((retainedWordRow repeatRadialRedSite).comp
      (extra.fanout sites))

@[simp] theorem radialRedSubdivisionSitesProgram_run
    (k count extra : ℕ) :
    radialRedSubdivisionSitesProgram.run ((k, count), extra) =
      let pairs := (List.range count).flatMap fun tile =>
        (List.range (2 * k * (k + 1))).map fun red =>
          (tile, red)
      (pairs.map (fun pair => radialRedSiteEntryNumber
        k pair.1 pair.2)).flatMap (List.replicate extra) := by
  simp [radialRedSubdivisionSitesProgram, List.flatMap_def,
    List.map_map]

/-- The physical schedule is the exact certified red-only series
schedule of the compact source join. -/
theorem radialRedSubdivisionSitesProgram_correct
    (code : Undec.Core.Holant.Source.MapCode)
    (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) (extra : ℕ) :
    radialRedSubdivisionSitesProgram.run
        ((k, code.edgeCount), extra) =
      (radialSourceJoinedRedSubdivisionSites
        code hwell k hk extra).map Fin.val := by
  rw [radialRedSubdivisionSitesProgram_run]
  have hsites := radialRepeatedRedSiteListProgram_correct
    k hk code.edgeCount
  rw [radialRepeatedRedSiteListProgram_run] at hsites
  dsimp only
  rw [hsites]
  have hcomm (xs : List
      (Fin (radialSourceJoinedMap code hwell k hk).dartCount)) :
      (xs.map Fin.val).flatMap (List.replicate extra) =
        (xs.flatMap (List.replicate extra)).map Fin.val := by
    induction xs with
    | nil => rfl
    | cons x rest ih =>
        simp [ih]
  change ((radialRepeatedRedEdgeNumericSiteList
      k hk code.edgeCount).map Fin.val).flatMap
        (List.replicate extra) =
    ((radialRepeatedRedEdgeNumericSiteList
      k hk code.edgeCount).flatMap
        (List.replicate extra)).map Fin.val
  exact hcomm (radialRepeatedRedEdgeNumericSiteList
    k hk code.edgeCount)

end Undec.Core.Holant.Problem
