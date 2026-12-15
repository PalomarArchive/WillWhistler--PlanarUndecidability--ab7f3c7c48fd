module

public import Undec.Core.Holant.Problem.PlanarPottsSeriesSampleTablesProgram
public import Undec.Core.Holant.Problem.PlanarPottsPublicWordSerializer
public import Undec.Core.Holant.Problem.PlanarPottsPendantWordSize
public import Undec.Core.Holant.Problem.PlanarPottsRepresentativeCount
public import Mathlib.Tactic

/-!
# Public word from a source-paid unary series count

The numeric table fold is serialized to the official plane-map word.
For counts at most the source-word sample budget, the resulting public
word has a uniform quartic bound in the original word length.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Rows" => prodBitEncoding NL NL
local notation "U" => unaryNatBitEncoding
local notation "Input" => prodBitEncoding Rows U
local notation "B" => alphabetWordBitEncoding

/-- Framed public count and joined table fields for a variable-length
series query. -/
noncomputable def seriesSampleAllFieldsProgram :
    Program ((List ℕ × List ℕ) × ℕ) (ℕ × List ℕ)
      Input (prodBitEncoding N NL) := by
  let rotationField := projectFirst NL NL
  let pairingField := projectSecond NL NL
  let count := (lengthFramedList N).comp rotationField
  let joined := (appendFramedList N).comp (rotationField.fanout pairingField)
  exact (count.fanout joined).comp seriesSampleAllTablesProgram

@[simp] theorem seriesSampleAllFieldsProgram_run
    (tables : List ℕ × List ℕ) (k : ℕ) :
    seriesSampleAllFieldsProgram.run (tables, k) =
      let result := seriesSampleAllTablesProgram.run (tables, k)
      (result.1.length, result.1 ++ result.2) := rfl

theorem seriesSampleAllFieldsProgram_correct
    (input : PlanarPottsInput) (k : ℕ) :
    seriesSampleAllFieldsProgram.run (numericPottsTables input, k) =
      numericPottsPublicFields
        (seriesSubdivideAllPlanarPottsInput input k) := by
  rw [seriesSampleAllFieldsProgram_run,
    seriesSampleAllTablesProgram_correct]
  simp [numericPottsPublicFields,
    numericPottsTables_rotation_length]

/-- Physical standard-TM2 writer of the official all-edge series
query word from framed tables and a unary count. -/
noncomputable def seriesSampleAllWordProgram :
    Program ((List ℕ × List ℕ) × ℕ) (List Alphabet)
      Input B :=
  publicFieldsWord.comp seriesSampleAllFieldsProgram

theorem seriesSampleAllWordProgram_correct
    (input : PlanarPottsInput) (k : ℕ) :
    seriesSampleAllWordProgram.run (numericPottsTables input, k) =
      encodePlanarPottsInput
        (seriesSubdivideAllPlanarPottsInput input k) := by
  change publicFieldsWord.run
    (seriesSampleAllFieldsProgram.run
      (numericPottsTables input, k)) = _
  rw [seriesSampleAllFieldsProgram_correct]
  exact publicFieldsWord_input _

/-- A source-word bounded number of subdivisions creates at most a
quadratic number of darts. The bound includes loops and parallel
edges. -/
theorem seriesSample_dartCount_le_publicWord_sq
    (input : PlanarPottsInput) (k : ℕ)
    (hk : k ≤ 3 * (encodePlanarPottsInput input).length + 1) :
    (seriesSubdivideAllPlanarPottsInput input k).val.dartCount + 1 ≤
      10 * ((encodePlanarPottsInput input).length + 1) ^ 2 := by
  let n := input.val.dartCount
  let L := (encodePlanarPottsInput input).length
  have hcount := seriesSubdivideAll_dartCount input k
  have hrep :
      (planarPottsEdgeRepresentatives input.val).card ≤ n := by
    have h := Finset.card_le_card
      (Finset.subset_univ (planarPottsEdgeRepresentatives input.val))
    simpa [n] using h
  have hn : n ≤ L :=
    dartCount_le_encodePlanarPottsInput_length input
  have hmul :
      (planarPottsEdgeRepresentatives input.val).card * k ≤
        L * (3 * L + 1) :=
    Nat.mul_le_mul hrep (by simpa [L] using hk) |>.trans
      (Nat.mul_le_mul_right _ hn)
  nlinarith

/-- The serialized official query has a uniform quartic source-word
bound for every interpolation index in the source-paid row. -/
theorem seriesSample_publicWord_length_le
    (input : PlanarPottsInput) (k : ℕ)
    (hk : k ≤ 3 * (encodePlanarPottsInput input).length + 1) :
    (encodePlanarPottsInput
      (seriesSubdivideAllPlanarPottsInput input k)).length ≤
        200 * ((encodePlanarPottsInput input).length + 1) ^ 4 + 4 := by
  let M :=
    (seriesSubdivideAllPlanarPottsInput input k).val.dartCount + 1
  let L := (encodePlanarPottsInput input).length
  have hword := encodePlanarPottsInput_length_le_dartCount
    (seriesSubdivideAllPlanarPottsInput input k)
  have hsize := seriesSample_dartCount_le_publicWord_sq
    input k hk
  have hmul : M * M ≤
      (10 * (L + 1) ^ 2) * (10 * (L + 1) ^ 2) :=
    Nat.mul_le_mul hsize hsize
  nlinarith

end Undec.Core.Holant.Problem.Potts
