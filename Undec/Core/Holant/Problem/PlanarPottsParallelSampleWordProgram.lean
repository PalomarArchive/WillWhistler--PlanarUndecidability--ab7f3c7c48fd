module

public import Undec.Core.Holant.Problem.PlanarPottsParallelAllFieldsProgram
public import Undec.Core.Holant.Problem.PlanarPottsParallelPublicWordBound
public import Undec.Core.Holant.Problem.PlanarPottsPublicWordSerializer
public import Mathlib.Tactic

/-!
# Public word for variable-count all-edge parallel thickening

The physical writer takes a unary insertion count and certified
source rows. Its output is the exact official encoded plane map. The
word-sample bound below covers every exponent in the fixed-scalar
interpolation schedule `0, …, 3|source word|`.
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
local notation "Source" => prodBitEncoding U Rows
local notation "B" => alphabetWordBitEncoding

/-- Physical standard-TM2 writer for an official public plane-map
word, with a separately supplied unary parallel-copy count. -/
noncomputable def parallelAllWordProgram :
    Program (ℕ × (List ℕ × List ℕ)) (List Alphabet) Source B :=
  publicFieldsWord.comp parallelAllFieldsProgram

/-- Exact output on every certified public plane map and every
nonnegative number of additional copies. -/
theorem parallelAllWordProgram_correct
    (input : PlanarPottsInput) (k : ℕ) :
    parallelAllWordProgram.run (k, numericPottsTables input) =
      encodePlanarPottsInput
        (parallelThickenAllPlanarPottsInput input k) := by
  change publicFieldsWord.run
    (parallelAllFieldsProgram.run
      (k, numericPottsTables input)) = _
  rw [parallelAllFieldsProgram_correct]
  exact publicFieldsWord_input _

/-- The word-sample range permits up to `3L+1` additional copies,
where `L` is the official source word length. This yields a quadratic
dart count uniformly across the whole schedule. -/
theorem parallelAll_sample_dartCount_le_publicWord_sq
    (input : PlanarPottsInput) (k : ℕ)
    (hk : k ≤ 3 * (encodePlanarPottsInput input).length + 1) :
    (parallelThickenAllPlanarPottsInput input k).val.dartCount + 1 ≤
      3 * ((encodePlanarPottsInput input).length + 1) ^ 2 := by
  let n := input.val.dartCount
  let m := (planarPottsEdgeRepresentatives input.val).card
  let L := (encodePlanarPottsInput input).length
  have hcount := parallelThickenAll_dartCount input k
  have hrep :=
    planarPottsEdgeRepresentatives_two_mul_card_eq_dartCount
      input.val input.property.1
  have hn : n ≤ L :=
    dartCount_le_encodePlanarPottsInput_length input
  have hmul : n * k ≤ L * (3 * L + 1) :=
    Nat.mul_le_mul hn hk
  nlinarith

/-- Exact public-word output size for all fixed-scalar interpolation
sample indices, including binary indices and punctuation. -/
theorem parallelAll_sample_publicWord_length_le
    (input : PlanarPottsInput) (k : ℕ)
    (hk : k ≤ 3 * (encodePlanarPottsInput input).length + 1) :
    (encodePlanarPottsInput
      (parallelThickenAllPlanarPottsInput input k)).length ≤
      18 * ((encodePlanarPottsInput input).length + 1) ^ 4 + 4 := by
  let M := (parallelThickenAllPlanarPottsInput input k).val.dartCount + 1
  let L := (encodePlanarPottsInput input).length
  have hword := encodePlanarPottsInput_length_le_dartCount
    (parallelThickenAllPlanarPottsInput input k)
  have hsize := parallelAll_sample_dartCount_le_publicWord_sq
    input k hk
  have hmul : M * M ≤
      (3 * (L + 1) ^ 2) * (3 * (L + 1) ^ 2) :=
    Nat.mul_le_mul hsize hsize
  nlinarith

end Undec.Core.Holant.Problem.Potts
