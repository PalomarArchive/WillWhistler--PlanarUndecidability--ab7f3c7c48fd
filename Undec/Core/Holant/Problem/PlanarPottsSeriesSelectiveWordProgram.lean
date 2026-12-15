module

public import Undec.Core.Holant.Problem.PlanarPottsSeriesSelectiveTablesProgram
public import Undec.Core.Holant.Problem.PlanarPottsSeriesSampleWordProgram
public import Mathlib.Tactic

/-!
# Official word for selected series subdivisions

The physical table writer takes the original map tables and a framed
list of original dart labels. This module serializes its certified
output as a public planar-Potts input word.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Rows" => prodBitEncoding NL NL
local notation "Input" => prodBitEncoding Rows NL
local notation "B" => alphabetWordBitEncoding

/-- Public count and concatenated tables for a selected series map. -/
noncomputable def selectiveSeriesFieldsProgram :
    Program ((List ℕ × List ℕ) × List ℕ) (ℕ × List ℕ)
      Input (prodBitEncoding N NL) := by
  let rotationField := projectFirst NL NL
  let pairingField := projectSecond NL NL
  let count := (lengthFramedList N).comp rotationField
  let joined := (appendFramedList N).comp (rotationField.fanout pairingField)
  exact (count.fanout joined).comp selectiveSeriesTablesProgram

@[simp] theorem selectiveSeriesFieldsProgram_run
    (tables : List ℕ × List ℕ) (sites : List ℕ) :
    selectiveSeriesFieldsProgram.run (tables, sites) =
      let result := selectiveSeriesTablesProgram.run (tables, sites)
      (result.1.length, result.1 ++ result.2) := rfl

theorem selectiveSeriesFieldsProgram_correct
    (input : PlanarPottsInput)
    (sites : List (Fin input.val.dartCount)) :
    selectiveSeriesFieldsProgram.run
        (numericPottsTables input, sites.map Fin.val) =
      numericPottsPublicFields
        (OriginalSeriesState.run sites
          (OriginalSeriesState.initial input)).input := by
  rw [selectiveSeriesFieldsProgram_run,
    selectiveSeriesTablesProgram_correct]
  simp [numericPottsPublicFields,
    numericPottsTables_rotation_length]

/-- Standard-TM2 writer of the official selected series input word. -/
noncomputable def selectiveSeriesWordProgram :
    Program ((List ℕ × List ℕ) × List ℕ) (List Alphabet)
      Input B :=
  publicFieldsWord.comp selectiveSeriesFieldsProgram

theorem selectiveSeriesWordProgram_correct
    (input : PlanarPottsInput)
    (sites : List (Fin input.val.dartCount)) :
    selectiveSeriesWordProgram.run
        (numericPottsTables input, sites.map Fin.val) =
      encodePlanarPottsInput
        (OriginalSeriesState.run sites
          (OriginalSeriesState.initial input)).input := by
  change publicFieldsWord.run
    (selectiveSeriesFieldsProgram.run
      (numericPottsTables input, sites.map Fin.val)) = _
  rw [selectiveSeriesFieldsProgram_correct]
  exact publicFieldsWord_input _

/-- The official output word is quadratic in the physically supplied
tables and site list. -/
theorem selectiveSeriesWord_length_le_source_sq
    (input : PlanarPottsInput)
    (sites : List (Fin input.val.dartCount)) :
    (encodePlanarPottsInput
      (OriginalSeriesState.run sites
        (OriginalSeriesState.initial input)).input).length ≤
      200 * ((Input).size
        (numericPottsTables input, sites.map Fin.val) + 1) ^ 2 + 4 := by
  let s := (Input).size (numericPottsTables input, sites.map Fin.val)
  let output := OriginalSeriesState.run sites
    (OriginalSeriesState.initial input)
  have hword := encodePlanarPottsInput_length_le_dartCount output.input
  have hnrows : input.val.dartCount ≤
      (Rows).size (numericPottsTables input) := by
    have hlen := length_le_listBitEncodingSize N
      (numericPottsTables input).1
    rw [numericPottsTables_rotation_length] at hlen
    change input.val.dartCount ≤
      (NL).size (numericPottsTables input).1 at hlen
    have hrowSize : (Rows).size (numericPottsTables input) =
        2 * (NL).size (numericPottsTables input).1 + 1 +
          (NL).size (numericPottsTables input).2 := by
      simp only [prodBitEncoding_size]
    omega
  have hn : input.val.dartCount ≤ s := by
    have hsource : (Rows).size (numericPottsTables input) ≤ s := by
      simp only [s, prodBitEncoding_size]
      omega
    exact hnrows.trans hsource
  have hsites : sites.length ≤ s := by
    have hlen := length_le_listBitEncodingSize N
      (sites.map Fin.val)
    have hle : (NL).size (sites.map Fin.val) ≤ s := by
      simp only [s, prodBitEncoding_size]
      omega
    simpa only [List.length_map] using hlen.trans hle
  have hdart := OriginalSeriesState.run_dartCount
    (OriginalSeriesState.initial input) sites
  have hbound : output.input.val.dartCount + 1 ≤ 3 * (s + 1) := by
    change (OriginalSeriesState.run sites
      (OriginalSeriesState.initial input)).input.val.dartCount + 1 ≤ _
    rw [hdart]
    change input.val.dartCount + 2 * sites.length + 1 ≤ _
    omega
  have hmul : (output.input.val.dartCount + 1) ^ 2 ≤
      (3 * (s + 1)) ^ 2 := by
    gcongr
  change (encodePlanarPottsInput output.input).length ≤
    200 * (s + 1) ^ 2 + 4
  nlinarith

end Undec.Core.Holant.Problem.Potts
