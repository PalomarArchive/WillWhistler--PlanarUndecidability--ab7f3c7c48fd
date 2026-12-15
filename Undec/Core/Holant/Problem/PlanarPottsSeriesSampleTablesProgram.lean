module

public import Undec.Core.Holant.Problem.PlanarPottsSeriesSampleScheduleProgram
public import Undec.Core.Holant.Problem.PlanarPottsSeriesAllFieldsProgram
public import Mathlib.Tactic

/-!
# Source-paid variable-length Potts series table fold

The path-extension count is unary input, so the size cap pays for
both the original table and the number of subdivisions. On a
certified plane map, the capped physical fold is the exact semantic
all-edge series construction for every count, including zero.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Complexity.TM2ThreadedListFold

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Rows" => prodBitEncoding NL NL
local notation "U" => unaryNatBitEncoding
local notation "Input" => prodBitEncoding Rows U
local notation "Capped" => prodBitEncoding U Rows

local notation "seriesSampleStepProgram" =>
  Program.comp seriesTables (swapProduct Rows N)

@[simp] private theorem seriesSampleStepProgram_run
    (tables : List ℕ × List ℕ) (site : ℕ) :
    (seriesSampleStepProgram).run (tables, site) =
      seriesNumericTables site tables := rfl

private theorem seriesSampleStep_stateAfter
    (tables : List ℕ × List ℕ) (sites : List ℕ) :
    stateAfter (seriesSampleStepProgram).run tables sites =
      seriesNumericRun sites tables := by
  induction sites generalizing tables with
  | nil => rfl
  | cons site rest ih =>
      simpa [stateAfter, seriesNumericRun] using
        ih (seriesNumericTables site tables)

private theorem seriesSamplePrefix_actual
    (input : PlanarPottsInput) (k : ℕ)
    (consumed remaining : List ℕ)
    (hsplit : (seriesSubdivisionSites input k).map Fin.val =
      consumed ++ remaining) :
    stateAfter (seriesSampleStepProgram).run
      (numericPottsTables input) consumed =
        numericPottsTables
          (OriginalSeriesState.run
            ((seriesSubdivisionSites input k).take consumed.length)
            (OriginalSeriesState.initial input)).input := by
  have hconsumed : consumed =
      ((seriesSubdivisionSites input k).take consumed.length).map Fin.val := by
    have htake := congrArg (List.take consumed.length) hsplit
    simpa only [List.map_take, List.take_append_of_le_length
      (Nat.le_refl consumed.length), List.take_length] using htake.symm
  conv_lhs => rw [hconsumed]
  rw [seriesSampleStep_stateAfter]
  exact seriesNumericRun_correct_state
    (OriginalSeriesState.initial input) _

/-- Every intermediate table fits a fourth-power cap in the physical
framed input size. This bound holds for arbitrary unary counts. -/
theorem seriesSampleTables_prefixSize_le_source
    (input : PlanarPottsInput) (k : ℕ)
    (consumed remaining : List ℕ)
    (hsplit : numericSeriesSites
      (numericPottsTables input).2 k = consumed ++ remaining) :
    (Rows).size (stateAfter (seriesSampleStepProgram).run
      (numericPottsTables input) consumed) ≤
        1000 * ((Input).size (numericPottsTables input, k) + 1) ^ 4 := by
  let s := (Input).size (numericPottsTables input, k)
  let sites := seriesSubdivisionSites input k
  have hsplit' : sites.map Fin.val = consumed ++ remaining := by
    simpa only [numericSeriesSites_correct] using hsplit
  let stage := OriginalSeriesState.run
    (sites.take consumed.length) (OriginalSeriesState.initial input)
  rw [seriesSamplePrefix_actual input k consumed remaining hsplit']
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
  have hk : k ≤ s := by
    have hsizek := value_le_unaryNatBitEncoding_size k
    have hle : (U).size k ≤ s := by
      simp only [s, prodBitEncoding_size]
      omega
    exact hsizek.trans hle
  have hrep :
      (planarPottsEdgeRepresentatives input.val).card ≤
        input.val.dartCount := by
    have h := Finset.card_le_card
      (Finset.subset_univ (planarPottsEdgeRepresentatives input.val))
    simpa using h
  have hconsumed : consumed.length ≤ sites.length := by
    have hlen := congrArg List.length hsplit'
    simp only [List.length_map, List.length_append] at hlen
    omega
  have hsites : sites.length =
      (planarPottsEdgeRepresentatives input.val).card * k :=
    seriesSubdivisionSites_length input k
  have hlength : consumed.length ≤ input.val.dartCount * k := by
    rw [hsites] at hconsumed
    exact hconsumed.trans (Nat.mul_le_mul_right _ hrep)
  have hmult : input.val.dartCount * k ≤ s * s :=
    Nat.mul_le_mul hn hk
  have hdart : stage.input.val.dartCount =
      input.val.dartCount + 2 * consumed.length := by
    have h := OriginalSeriesState.run_dartCount
      (OriginalSeriesState.initial input)
      (sites.take consumed.length)
    simp only [List.length_take, Nat.min_eq_left hconsumed] at h
    exact h
  have hbound : stage.input.val.dartCount ≤ 3 * (s + 1) ^ 2 := by
    rw [hdart]
    have h : consumed.length ≤ s * s := hlength.trans hmult
    nlinarith
  have hmul : stage.input.val.dartCount *
      (stage.input.val.dartCount + 1) ≤
        (3 * (s + 1) ^ 2) * (3 * (s + 1) ^ 2 + 1) :=
    Nat.mul_le_mul hbound (by omega)
  change (Rows).size (numericPottsTables stage.input) ≤
    1000 * (s + 1) ^ 4
  nlinarith

/-- Total standard-TM2 writer for a framed source table and a unary
subdivision count. Malformed tables can trigger the physical cap. -/
noncomputable def seriesSampleAllTablesProgram :
    Program ((List ℕ × List ℕ) × ℕ) (List ℕ × List ℕ)
      Input Rows := by
  let cap : Program _ ℕ Input U :=
    physicalMonomialBudget Input 1000 4
  let rows : Program _ (List ℕ × List ℕ) Input Rows :=
    projectFirst Rows U
  let prepared : Program _
      ((ℕ × (List ℕ × List ℕ)) × List ℕ)
      Input (prodBitEncoding Capped NL) :=
    (cap.fanout rows).fanout seriesSampleSitesProgram
  let folded : Program _ (ℕ × (List ℕ × List ℕ))
      Input Capped :=
    (cappedThreadFold Rows N seriesSampleStepProgram ([], [])).comp
      prepared
  exact (projectSecond U Rows).comp folded

/-- On a certified map and every unary count, the physical fold is
the exact all-edge series map's numeric tables. -/
theorem seriesSampleAllTablesProgram_correct
    (input : PlanarPottsInput) (k : ℕ) :
    seriesSampleAllTablesProgram.run (numericPottsTables input, k) =
      numericPottsTables
        (seriesSubdivideAllPlanarPottsInput input k) := by
  change ((cappedThreadFold Rows N seriesSampleStepProgram
    ([], [])).run
      (((physicalMonomialBudget Input 1000 4).run
        (numericPottsTables input, k), numericPottsTables input),
        seriesSampleSitesProgram.run (numericPottsTables input, k))).2 = _
  rw [physicalMonomialBudget_run, seriesSampleSitesProgram_run]
  rw [cappedThreadFold_run_of_prefixBound]
  · simp only [foldWords_eq_stateAfter,
      seriesSampleStep_stateAfter, numericSeriesSites_correct]
    exact seriesNumericRun_correct input k
  · intro consumed remaining hsplit
    exact seriesSampleTables_prefixSize_le_source input k
      consumed remaining hsplit

end Undec.Core.Holant.Problem.Potts
