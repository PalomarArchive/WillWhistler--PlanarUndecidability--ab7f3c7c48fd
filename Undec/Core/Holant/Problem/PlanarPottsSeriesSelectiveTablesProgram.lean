module

public import Undec.Core.Holant.Problem.PlanarPottsSeriesSampleTablesProgram
public import Mathlib.Tactic

/-!
# Source-paid series subdivision at selected original darts

A framed list supplies the original dart sites. The certified state
retains their numeric labels as subdivision grows, so this program
prints exactly the two tables of the selected series construction.
The list length is part of the physical input size.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Complexity.TM2ThreadedListFold

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Rows" => prodBitEncoding NL NL
local notation "Input" => prodBitEncoding Rows NL
local notation "U" => unaryNatBitEncoding
local notation "Capped" => prodBitEncoding U Rows

local notation "selectiveSeriesStepProgram" =>
  Program.comp seriesTables (swapProduct Rows N)

@[simp] private theorem selectiveSeriesStepProgram_run
    (tables : List ℕ × List ℕ) (site : ℕ) :
    (selectiveSeriesStepProgram).run (tables, site) =
      seriesNumericTables site tables := rfl

private theorem selectiveSeriesStep_stateAfter
    (tables : List ℕ × List ℕ) (sites : List ℕ) :
    stateAfter (selectiveSeriesStepProgram).run tables sites =
      seriesNumericRun sites tables := by
  induction sites generalizing tables with
  | nil => rfl
  | cons site rest ih =>
      simpa [stateAfter, seriesNumericRun] using
        ih (seriesNumericTables site tables)

private theorem selectiveSeriesPrefix_actual
    (input : PlanarPottsInput)
    (sites : List (Fin input.val.dartCount))
    (consumed remaining : List ℕ)
    (hsplit : sites.map Fin.val = consumed ++ remaining) :
    stateAfter (selectiveSeriesStepProgram).run
      (numericPottsTables input) consumed =
        numericPottsTables
          (OriginalSeriesState.run (sites.take consumed.length)
            (OriginalSeriesState.initial input)).input := by
  have hconsumed : consumed =
      (sites.take consumed.length).map Fin.val := by
    have htake := congrArg (List.take consumed.length) hsplit
    simpa only [List.map_take, List.take_append_of_le_length
      (Nat.le_refl consumed.length), List.take_length] using htake.symm
  conv_lhs => rw [hconsumed]
  rw [selectiveSeriesStep_stateAfter]
  exact seriesNumericRun_correct_state
    (OriginalSeriesState.initial input) _

/-- Every selected-subdivision prefix fits a fourth-power cap in the
framed table and site-list size. -/
theorem selectiveSeriesTables_prefixSize_le_source
    (input : PlanarPottsInput)
    (sites : List (Fin input.val.dartCount))
    (consumed remaining : List ℕ)
    (hsplit : sites.map Fin.val = consumed ++ remaining) :
    (Rows).size (stateAfter (selectiveSeriesStepProgram).run
      (numericPottsTables input) consumed) ≤
        1000 * ((Input).size
          (numericPottsTables input, sites.map Fin.val) + 1) ^ 4 := by
  let s := (Input).size (numericPottsTables input, sites.map Fin.val)
  let stage := OriginalSeriesState.run (sites.take consumed.length)
    (OriginalSeriesState.initial input)
  rw [selectiveSeriesPrefix_actual input sites consumed remaining hsplit]
  have hsize := numericPottsTables_framedSize_le stage.input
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
  have hconsumed : consumed.length ≤ sites.length := by
    have hlen := congrArg List.length hsplit
    simp only [List.length_map, List.length_append] at hlen
    omega
  have hdart : stage.input.val.dartCount =
      input.val.dartCount + 2 * consumed.length := by
    have h := OriginalSeriesState.run_dartCount
      (OriginalSeriesState.initial input) (sites.take consumed.length)
    simp only [List.length_take, Nat.min_eq_left hconsumed] at h
    exact h
  have hbound : stage.input.val.dartCount ≤ 3 * (s + 1) ^ 2 := by
    rw [hdart]
    have h : consumed.length ≤ s := hconsumed.trans hsites
    nlinarith
  have hmul : stage.input.val.dartCount *
      (stage.input.val.dartCount + 1) ≤
        (3 * (s + 1) ^ 2) * (3 * (s + 1) ^ 2 + 1) :=
    Nat.mul_le_mul hbound (by omega)
  have hone : 1 ≤ (s + 1) ^ 2 := by nlinarith
  have hpow : (s + 1) ^ 2 ≤ (s + 1) ^ 4 := by
    calc
      (s + 1) ^ 2 = (s + 1) ^ 2 * 1 := by omega
      _ ≤ (s + 1) ^ 2 * (s + 1) ^ 2 :=
        Nat.mul_le_mul_left _ hone
      _ = (s + 1) ^ 4 := by ring
  change (Rows).size (numericPottsTables stage.input) ≤
    1000 * (s + 1) ^ 4
  nlinarith

/-- Standard-TM2 writer for series subdivision at a supplied list of
original numeric darts. Malformed tables can trigger the cap. -/
noncomputable def selectiveSeriesTablesProgram :
    Program ((List ℕ × List ℕ) × List ℕ) (List ℕ × List ℕ)
      Input Rows := by
  let cap : Program _ ℕ Input U :=
    physicalMonomialBudget Input 1000 4
  let rows : Program _ (List ℕ × List ℕ) Input Rows :=
    projectFirst Rows NL
  let sites : Program _ (List ℕ) Input NL :=
    projectSecond Rows NL
  let prepared : Program _
      ((ℕ × (List ℕ × List ℕ)) × List ℕ)
      Input (prodBitEncoding Capped NL) :=
    (cap.fanout rows).fanout sites
  let folded : Program _ (ℕ × (List ℕ × List ℕ))
      Input Capped :=
    (cappedThreadFold Rows N selectiveSeriesStepProgram ([], [])).comp
      prepared
  exact (projectSecond U Rows).comp folded

/-- On a certified map and selected original darts, the physical
table writer agrees with the certified series construction. -/
theorem selectiveSeriesTablesProgram_correct
    (input : PlanarPottsInput)
    (sites : List (Fin input.val.dartCount)) :
    selectiveSeriesTablesProgram.run
        (numericPottsTables input, sites.map Fin.val) =
      numericPottsTables
        (OriginalSeriesState.run sites
          (OriginalSeriesState.initial input)).input := by
  change ((cappedThreadFold Rows N selectiveSeriesStepProgram
    ([], [])).run
      (((physicalMonomialBudget Input 1000 4).run
        (numericPottsTables input, sites.map Fin.val),
        numericPottsTables input), sites.map Fin.val)).2 = _
  rw [physicalMonomialBudget_run]
  rw [cappedThreadFold_run_of_prefixBound]
  · simp only [foldWords_eq_stateAfter,
      selectiveSeriesStep_stateAfter]
    exact seriesNumericRun_correct_state
      (OriginalSeriesState.initial input) sites
  · intro consumed remaining hsplit
    exact selectiveSeriesTables_prefixSize_le_source input sites
      consumed remaining hsplit

end Undec.Core.Holant.Problem.Potts
