module

public import Undec.Core.Holant.Problem.PlanarPottsSeriesScheduleProgram
public import Undec.Core.Holant.Problem.PlanarPottsFramedGuardChainSize
public import Undec.Core.Holant.Complexity.Structured.CappedThreadFold
public import Undec.Core.Holant.Complexity.Structured.PhysicalMonomialBudget
public import Mathlib.Tactic

/-!
# Source-paid physical all-edge series table fold

The actual program is a guarded standard-TM2 fold of the checked
one-step table writer over the source-paid numeric site schedule. Its
unary cap is computed from the original framed tables. A separate
prefix theorem below proves the guard never resets on certified
plane-map inputs.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Complexity.TM2ThreadedListFold

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Rows" => prodBitEncoding NL NL
local notation "U" => unaryNatBitEncoding
local notation "Capped" => prodBitEncoding U Rows

local notation "seriesStepProgram" =>
  Program.comp seriesTables (swapProduct Rows N)

@[simp] theorem seriesStepProgram_run
    (tables : List ℕ × List ℕ) (site : ℕ) :
    (seriesStepProgram).run (tables, site) =
      seriesNumericTables site tables := rfl

private theorem seriesStep_stateAfter
    (tables : List ℕ × List ℕ) (sites : List ℕ) :
    stateAfter (seriesStepProgram).run tables sites =
      seriesNumericRun sites tables := by
  induction sites generalizing tables with
  | nil => rfl
  | cons site rest ih =>
      simpa [stateAfter, seriesNumericRun] using
        ih (seriesNumericTables site tables)

/-- A consumed prefix of the source-paid schedule is the corresponding
prefix of the certified series writer. -/
private theorem seriesPrefix_actual
    (input : PlanarPottsInput)
    (consumed remaining : List ℕ)
    (hsplit : (seriesSubdivisionSites input
      (input.val.dartCount + 1)).map Fin.val =
        consumed ++ remaining) :
    stateAfter (seriesStepProgram).run
      (numericPottsTables input) consumed =
        numericPottsTables
          (OriginalSeriesState.run
            ((seriesSubdivisionSites input
              (input.val.dartCount + 1)).take consumed.length)
            (OriginalSeriesState.initial input)).input := by
  have hconsumed : consumed =
      ((seriesSubdivisionSites input
        (input.val.dartCount + 1)).take consumed.length).map Fin.val := by
    have htake := congrArg (List.take consumed.length) hsplit
    simpa only [List.map_take, List.take_append_of_le_length
      (Nat.le_refl consumed.length), List.take_length] using htake.symm
  conv_lhs => rw [hconsumed]
  rw [seriesStep_stateAfter]
  exact seriesNumericRun_correct_state
    (OriginalSeriesState.initial input) _

/-- The source rows pay for every certified intermediate table.
The exponent four comes from at most a quadratic number of new darts,
each with a linearly bounded numeric table entry. -/
theorem seriesAllTables_prefixSize_le_source
    (input : PlanarPottsInput)
    (consumed remaining : List ℕ)
    (hsplit : numericSeriesSites
      (numericPottsTables input).2
      ((numericPottsTables input).1.length + 1) =
        consumed ++ remaining) :
    (Rows).size (stateAfter (seriesStepProgram).run
      (numericPottsTables input) consumed) ≤
        1000 * ((Rows).size (numericPottsTables input) + 1) ^ 4 := by
  let s := (Rows).size (numericPottsTables input)
  let sites := seriesSubdivisionSites input
    (input.val.dartCount + 1)
  have hsplit' : sites.map Fin.val = consumed ++ remaining := by
    simpa only [numericPottsTables_rotation_length,
      numericSeriesSites_correct] using hsplit
  let stage := OriginalSeriesState.run
    (sites.take consumed.length) (OriginalSeriesState.initial input)
  rw [seriesPrefix_actual input consumed remaining hsplit']
  have hsize := numericPottsTables_framedSize_le stage.input
  have hn : input.val.dartCount ≤ s := by
    have hlen := length_le_listBitEncodingSize N
      (numericPottsTables input).1
    rw [numericPottsTables_rotation_length] at hlen
    change input.val.dartCount ≤
      (NL).size (numericPottsTables input).1 at hlen
    have hrowSize : s =
        2 * (NL).size (numericPottsTables input).1 + 1 +
          (NL).size (numericPottsTables input).2 := by
      simp only [s, prodBitEncoding_size]
    omega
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
      (planarPottsEdgeRepresentatives input.val).card *
        (input.val.dartCount + 1) :=
    seriesSubdivisionSites_length input _
  have hlength : consumed.length ≤
      input.val.dartCount * (input.val.dartCount + 1) := by
    rw [hsites] at hconsumed
    exact hconsumed.trans
      (Nat.mul_le_mul_right _ hrep)
  have hmult : input.val.dartCount *
      (input.val.dartCount + 1) ≤ s * (s + 1) :=
    Nat.mul_le_mul hn (by omega)
  have hdart : stage.input.val.dartCount =
      input.val.dartCount + 2 * consumed.length := by
    have h := OriginalSeriesState.run_dartCount
      (OriginalSeriesState.initial input)
      (sites.take consumed.length)
    simp only [List.length_take,
      Nat.min_eq_left hconsumed] at h
    exact h
  have hbound : stage.input.val.dartCount ≤ 3 * (s + 1) ^ 2 := by
    rw [hdart]
    have h : consumed.length ≤ s * (s + 1) :=
      hlength.trans hmult
    nlinarith
  have hmul : stage.input.val.dartCount *
      (stage.input.val.dartCount + 1) ≤
        (3 * (s + 1) ^ 2) *
          (3 * (s + 1) ^ 2 + 1) :=
    Nat.mul_le_mul hbound (by omega)
  change (Rows).size (numericPottsTables stage.input) ≤
    1000 * (s + 1) ^ 4
  nlinarith

/-- The all-input standard-TM2 writer; on malformed rows, its physical
cap may reset the state, while certified rows satisfy the exactness
theorem proved below. -/
noncomputable def seriesAllTablesProgram :
    Program (List ℕ × List ℕ) (List ℕ × List ℕ) Rows Rows := by
  let cap : Program _ ℕ Rows U :=
    physicalMonomialBudget Rows 1000 4
  let prepared : Program _
      ((ℕ × (List ℕ × List ℕ)) × List ℕ)
      Rows (prodBitEncoding Capped NL) :=
    (cap.fanout (Program.identity Rows)).fanout
      seriesSitesProgram
  let folded : Program _ (ℕ × (List ℕ × List ℕ))
      Rows Capped :=
    (cappedThreadFold Rows N seriesStepProgram ([], [])).comp
      prepared
  exact (projectSecond U Rows).comp folded

/-- On a certified public plane input the physical cap never resets:
the program returns the literal rotation and pairing rows after
subdividing every edge `n+1` times. -/
theorem seriesAllTablesProgram_correct
    (input : PlanarPottsInput) :
    seriesAllTablesProgram.run (numericPottsTables input) =
      numericPottsTables
        (seriesSubdivideAllPlanarPottsInput input
          (input.val.dartCount + 1)) := by
  change ((cappedThreadFold Rows N seriesStepProgram
    ([], [])).run
      (((physicalMonomialBudget Rows 1000 4).run
        (numericPottsTables input), numericPottsTables input),
        seriesSitesProgram.run (numericPottsTables input))).2 = _
  rw [physicalMonomialBudget_run, seriesSitesProgram_run]
  rw [cappedThreadFold_run_of_prefixBound]
  · simp only [foldWords_eq_stateAfter,
      seriesStep_stateAfter,
      numericPottsTables_rotation_length,
      numericSeriesSites_correct]
    exact seriesNumericRun_correct input _
  · intro consumed remaining hsplit
    exact seriesAllTables_prefixSize_le_source input
      consumed remaining hsplit

/-- Standard-TM2 conversion of the all-edge output rows to the public
count and concatenated table fields. -/
noncomputable def seriesAllFieldsProgram :
    Program (List ℕ × List ℕ) (ℕ × List ℕ)
      Rows (prodBitEncoding N NL) := by
  let rotationField := projectFirst NL NL
  let pairingField := projectSecond NL NL
  let count := (lengthFramedList N).comp rotationField
  let joined := (appendFramedList N).comp (rotationField.fanout pairingField)
  exact (count.fanout joined).comp seriesAllTablesProgram

@[simp] theorem seriesAllFieldsProgram_run
    (tables : List ℕ × List ℕ) :
    seriesAllFieldsProgram.run tables =
      let result := seriesAllTablesProgram.run tables
      (result.1.length, result.1 ++ result.2) := rfl

/-- The count and table fields are exactly those of the certified
all-edge plane-map output. -/
theorem seriesAllFieldsProgram_correct
    (input : PlanarPottsInput) :
    seriesAllFieldsProgram.run (numericPottsTables input) =
      numericPottsPublicFields
        (seriesSubdivideAllPlanarPottsInput input
          (input.val.dartCount + 1)) := by
  rw [seriesAllFieldsProgram_run,
    seriesAllTablesProgram_correct]
  simp [numericPottsPublicFields,
    numericPottsTables_rotation_length]

end Undec.Core.Holant.Problem.Potts
