module

public import Undec.Core.Holant.Problem.PlanarPottsRadialE5DiagonalInterpolation
public import Undec.Core.Holant.Problem.PlanarPottsSubsetGraphicRank
public import Undec.Core.Holant.Complexity.Structured.RationalListProduct
public import Undec.Core.Holant.Complexity.Structured.FramedListZipDefault
public import Mathlib.Tactic

/-!
# Source-paid E5 diagonal nodes and normalized samples

The physical width schedule pays for each rational power of `q-1`.
One program prints the exact diagonal node row; another divides a
supplied rational coefficient row entrywise by the same nonzero powers.
The selected radial coefficient equation remains a separate premise.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Problem.Potts

local notation "P" => pottsInputBitEncoding
local notation "U" => unaryNatBitEncoding
local notation "Q" => ratBitEncoding
local notation "SourceWidth" => prodBitEncoding P U
local notation "RatRow" => listBitEncoding Q
local notation "SourceRatRow" => prodBitEncoding P RatRow

/-- Compute `(q-1)^(predecessor+1)` from a unary predecessor frame.
The fixed `q` determines the constant rational base. -/
noncomputable def radialE5PowerAtWidthProgram (q : ℕ) :
    Program (PlanarPottsInput × ℕ) ℚ SourceWidth Q := by
  let predecessor : Program _ ℕ SourceWidth U :=
    projectSecond P U
  let markers := unaryMarkers.comp (successorUnary.comp predecessor)
  let factors := (mapFramedList
    (constant unitBitEncoding Q ((q : ℚ) - 1))).comp markers
  exact rationalListProduct.comp factors

@[simp] theorem radialE5PowerAtWidthProgram_run
    (q : ℕ) (source : PlanarPottsInput) (predecessor : ℕ) :
    (radialE5PowerAtWidthProgram q).run (source, predecessor) =
      ((q : ℚ) - 1) ^ (predecessor + 1) := by
  simp [radialE5PowerAtWidthProgram, unaryMarkers,
    List.prod_replicate]

/-- Add one to the costed power to obtain the diagonal Tutte point. -/
noncomputable def radialE5NodeAtWidthProgram (q : ℕ) :
    Program (PlanarPottsInput × ℕ) ℚ SourceWidth Q :=
  rationalAddition.comp
    ((constant SourceWidth Q 1).fanout
      (radialE5PowerAtWidthProgram q))

@[simp] theorem radialE5NodeAtWidthProgram_run
    (q : ℕ) (source : PlanarPottsInput) (predecessor : ℕ) :
    (radialE5NodeAtWidthProgram q).run (source, predecessor) =
      radialE5DiagonalNode q (predecessor + 1) := by
  simp [radialE5NodeAtWidthProgram, radialE5DiagonalNode]

/-- The complete `2N+1` distinct node row is printed by a standard
TM2 program from the public source map. -/
noncomputable def radialE5DiagonalNodesProgram (q : ℕ) :
    Program PlanarPottsInput (List ℚ) P RatRow :=
  (mapFramedList (radialE5NodeAtWidthProgram q)).comp
    radialE5SourceWidthScheduleProgram

@[simp] theorem radialE5DiagonalNodesProgram_run
    (q : ℕ) (source : PlanarPottsInput) :
    (radialE5DiagonalNodesProgram q).run source =
      radialE5DiagonalNodes q source.val.edgeCount := by
  simp [radialE5DiagonalNodesProgram,
    radialE5SourceWidthScheduleProgram_run,
    radialE5DiagonalNodes, List.map_map]

/-- Divide one exact coefficient by the corresponding costed power. -/
noncomputable def radialE5NormalizeAtWidthProgram (q : ℕ) :
    Program ((PlanarPottsInput × ℕ) × ℚ) ℚ
      (prodBitEncoding SourceWidth Q) Q := by
  let sourceWidth : Program _ (PlanarPottsInput × ℕ)
      (prodBitEncoding SourceWidth Q) SourceWidth :=
    projectFirst SourceWidth Q
  let raw : Program _ ℚ (prodBitEncoding SourceWidth Q) Q :=
    projectSecond SourceWidth Q
  exact rationalDivision.comp
    (raw.fanout ((radialE5PowerAtWidthProgram q).comp sourceWidth))

@[simp] theorem radialE5NormalizeAtWidthProgram_run
    (q : ℕ) (source : PlanarPottsInput)
    (predecessor : ℕ) (raw : ℚ) :
    (radialE5NormalizeAtWidthProgram q).run
      ((source, predecessor), raw) =
        raw / ((q : ℚ) - 1) ^ (predecessor + 1) := by
  simp [radialE5NormalizeAtWidthProgram]

/-- Pair a physical raw coefficient row with the source-paid width
schedule, using zero only if an arbitrary input row is short. -/
noncomputable def radialE5NormalizeCoefficientRowProgram (q : ℕ) :
    Program (PlanarPottsInput × List ℚ) (List ℚ)
      SourceRatRow RatRow := by
  let source : Program _ PlanarPottsInput SourceRatRow P :=
    projectFirst P RatRow
  let raw : Program _ (List ℚ) SourceRatRow RatRow :=
    projectSecond P RatRow
  let widths := radialE5SourceWidthScheduleProgram.comp source
  let paired := (zipFramedListsWithDefault SourceWidth Q 0).comp
    (widths.fanout raw)
  exact (mapFramedList (radialE5NormalizeAtWidthProgram q)).comp paired

theorem radialE5NormalizeCoefficientRowProgram_run
    (q : ℕ) (source : PlanarPottsInput) (raw : List ℚ) :
    (radialE5NormalizeCoefficientRowProgram q).run (source, raw) =
      ((zipFramedListsWithDefault SourceWidth Q 0).run
        (radialE5SourceWidthScheduleProgram.run source, raw)).map
          (radialE5NormalizeAtWidthProgram q).run := by
  simp [radialE5NormalizeCoefficientRowProgram,
    Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, mapFramedList_run]

/-- With the supplied full-edge rank identity, the general radial
normalization exponent is the width itself. If the supplied raw row
obeys the selected-coefficient equation, the costed division machine
returns the exact ordered diagonal evaluation samples. -/
theorem radialE5NormalizeCoefficientRowProgram_correct
    (q : ℕ) (hq : 4 ≤ q)
    (source : PlanarPottsInput) (raw : List ℚ)
    (hfull : source.val.vertexCount -
      planarPottsSubsetGraphicRank source
        (planarPottsEdgeRepresentatives source.val) = 1)
    (hraw : raw =
      (List.range (2 * source.val.edgeCount + 1)).map
        (fun predecessor =>
          ((q : ℚ) - 1) ^
            ((predecessor + 1) *
              (source.val.vertexCount -
                planarPottsSubsetGraphicRank source
                  (planarPottsEdgeRepresentatives source.val))) *
            ((planarPottsDiagonalRankPolynomial source).map
              (Int.castRingHom ℚ)).eval
                (radialE5DiagonalNode q (predecessor + 1)))) :
    (radialE5NormalizeCoefficientRowProgram q).run (source, raw) =
      (radialE5DiagonalNodes q source.val.edgeCount).map
        (((planarPottsDiagonalRankPolynomial source).map
          (Int.castRingHom ℚ)).eval) := by
  let count := 2 * source.val.edgeCount + 1
  let curve := (planarPottsDiagonalRankPolynomial source).map
    (Int.castRingHom ℚ)
  have hlength :
      (radialE5SourceWidthScheduleProgram.run source).length =
        raw.length := by
    rw [radialE5SourceWidthScheduleProgram_run, hraw]
    simp
  rw [radialE5NormalizeCoefficientRowProgram_run,
    zipFramedListsWithDefault_eq_zip_of_length_eq
      SourceWidth Q 0
      (radialE5SourceWidthScheduleProgram.run source)
      raw hlength]
  rw [radialE5SourceWidthScheduleProgram_run, hraw]
  have hzipMap {α β γ : Type} (xs : List α)
      (f : α → β) (g : α → γ) :
      (xs.map f).zip (xs.map g) =
        xs.map (fun x => (f x, g x)) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  rw [hzipMap, List.map_map]
  simp only [radialE5DiagonalNodes, List.map_map,
    Function.comp_def] at ⊢
  change (List.range count).map
      (fun predecessor =>
        (radialE5NormalizeAtWidthProgram q).run
          ((source, predecessor),
            ((q : ℚ) - 1) ^
              ((predecessor + 1) *
                (source.val.vertexCount -
                  planarPottsSubsetGraphicRank source
                    (planarPottsEdgeRepresentatives source.val))) *
              curve.eval
                (radialE5DiagonalNode q (predecessor + 1)))) =
    (List.range count).map
      (fun predecessor =>
        curve.eval (radialE5DiagonalNode q (predecessor + 1)))
  apply List.map_congr_left
  intro predecessor hpredecessor
  rw [radialE5NormalizeAtWidthProgram_run, hfull, Nat.mul_one]
  have hbase : (q : ℚ) - 1 ≠ 0 := by
    have hq' : (4 : ℚ) ≤ q := by exact_mod_cast hq
    linarith
  have hpow : ((q : ℚ) - 1) ^ (predecessor + 1) ≠ 0 :=
    pow_ne_zero _ hbase
  simp [hpow]

end Undec.Core.Holant.Problem
