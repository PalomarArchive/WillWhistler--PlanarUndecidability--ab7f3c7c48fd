module

public import Undec.Core.Holant.Problem.PlanarPottsParallelScheduleProgram
public import Undec.Core.Holant.Problem.PlanarPottsFramedGuardChainSize
public import Undec.Core.Holant.Complexity.Structured.CappedThreadFold
public import Undec.Core.Holant.Complexity.Structured.PhysicalMonomialBudget
public import Mathlib.Tactic

/-!
# Source-paid physical all-edge parallel table fold

The unary count and the original numeric rows determine a grouped
site schedule. The standard-TM2 fold uses a polynomial cap computed
from this complete source packet. On certified plane maps every prefix
is itself a certified parallel insertion, so the cap never resets.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Complexity.TM2ThreadedListFold

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Rows" => prodBitEncoding NL NL
local notation "U" => unaryNatBitEncoding
local notation "Source" => prodBitEncoding U Rows
local notation "Capped" => prodBitEncoding U Rows

local notation "parallelStepProgram" =>
  Program.comp parallelTablesProgram (swapProduct Rows N)

@[simp] private theorem parallelStepProgram_run
    (tables : List ℕ × List ℕ) (site : ℕ) :
    (parallelStepProgram).run (tables, site) =
      parallelNumericTables site tables := by
  simp

private theorem parallelStep_stateAfter
    (tables : List ℕ × List ℕ) (sites : List ℕ) :
    stateAfter (parallelStepProgram).run tables sites =
      parallelNumericRun sites tables := by
  induction sites generalizing tables with
  | nil => rfl
  | cons site rest ih =>
      simpa [stateAfter, parallelNumericRun] using
        ih (parallelNumericTables site tables)

private theorem parallelPrefix_actual
    (input : PlanarPottsInput) (k : ℕ)
    (consumed remaining : List ℕ)
    (hsplit : (seriesSubdivisionSites input k).map Fin.val =
      consumed ++ remaining) :
    stateAfter (parallelStepProgram).run
      (numericPottsTables input) consumed =
        numericPottsTables
          (OriginalParallelState.run
            ((seriesSubdivisionSites input k).take consumed.length)
            (OriginalParallelState.initial input)).input := by
  have hconsumed : consumed =
      ((seriesSubdivisionSites input k).take consumed.length).map Fin.val := by
    have htake := congrArg (List.take consumed.length) hsplit
    simpa only [List.map_take, List.take_append_of_le_length
      (Nat.le_refl consumed.length), List.take_length] using htake.symm
  conv_lhs => rw [hconsumed]
  rw [parallelStep_stateAfter]
  exact parallelNumericRun_correct_state
    (OriginalParallelState.initial input) _

/-- Every certified intermediate table fits the unary cap computed
from the complete `(count, source rows)` packet. -/
theorem parallelAllTables_prefixSize_le_source
    (input : PlanarPottsInput) (k : ℕ)
    (consumed remaining : List ℕ)
    (hsplit : numericSeriesSites
      (numericPottsTables input).2 k = consumed ++ remaining) :
    (Rows).size (stateAfter (parallelStepProgram).run
      (numericPottsTables input) consumed) ≤
        1000 * ((Source).size (k, numericPottsTables input) + 1) ^ 4 := by
  let s := (Source).size (k, numericPottsTables input)
  let sites := seriesSubdivisionSites input k
  have hsplit' : sites.map Fin.val = consumed ++ remaining := by
    simpa only [numericSeriesSites_correct] using hsplit
  let stage := OriginalParallelState.run
    (sites.take consumed.length) (OriginalParallelState.initial input)
  rw [parallelPrefix_actual input k consumed remaining hsplit']
  have hsize := numericPottsTables_framedSize_le stage.input
  have hn : input.val.dartCount ≤ s := by
    have hlen := length_le_listBitEncodingSize N
      (numericPottsTables input).1
    rw [numericPottsTables_rotation_length] at hlen
    change input.val.dartCount ≤
      (NL).size (numericPottsTables input).1 at hlen
    have hrowSize : (Rows).size (numericPottsTables input) =
        2 * (NL).size (numericPottsTables input).1 + 1 +
          (NL).size (numericPottsTables input).2 := by
      simp only [prodBitEncoding_size]
    have hsource : s =
        2 * (U).size k + 1 + (Rows).size (numericPottsTables input) := by
      simp only [s, prodBitEncoding_size]
    omega
  have hk : k ≤ s := by
    have hunary : k ≤ (U).size k :=
      value_le_unaryNatBitEncoding_size k
    have hsource : s =
        2 * (U).size k + 1 + (Rows).size (numericPottsTables input) := by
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
      (planarPottsEdgeRepresentatives input.val).card * k :=
    seriesSubdivisionSites_length input k
  have hlength : consumed.length ≤
      (planarPottsEdgeRepresentatives input.val).card * k := by
    rw [hsites] at hconsumed
    exact hconsumed
  have hmult :
      (planarPottsEdgeRepresentatives input.val).card * k ≤ s * s :=
    Nat.mul_le_mul (hrep.trans hn) hk
  have hdart : stage.input.val.dartCount =
      input.val.dartCount + 2 * consumed.length := by
    have h := OriginalParallelState.run_dartCount
      (OriginalParallelState.initial input)
      (sites.take consumed.length)
    simp only [List.length_take,
      Nat.min_eq_left hconsumed] at h
    exact h
  have hbound : stage.input.val.dartCount ≤ 3 * (s + 1) ^ 2 := by
    rw [hdart]
    have h : consumed.length ≤ s * s :=
      hlength.trans hmult
    nlinarith
  have hmul : stage.input.val.dartCount *
      (stage.input.val.dartCount + 1) ≤
        (3 * (s + 1) ^ 2) * (3 * (s + 1) ^ 2 + 1) :=
    Nat.mul_le_mul hbound (by omega)
  change (Rows).size (numericPottsTables stage.input) ≤
    1000 * (s + 1) ^ 4
  nlinarith

/-- Total standard-TM2 all-edge table writer. Malformed inputs may
trigger the physical cap; certified rows satisfy the exactness theorem. -/
noncomputable def parallelAllTablesProgram :
    Program (ℕ × (List ℕ × List ℕ)) (List ℕ × List ℕ)
      Source Rows := by
  let cap : Program _ ℕ Source U :=
    physicalMonomialBudget Source 1000 4
  let rows : Program _ (List ℕ × List ℕ) Source Rows :=
    projectSecond U Rows
  let prepared : Program _
      ((ℕ × (List ℕ × List ℕ)) × List ℕ)
      Source (prodBitEncoding Capped NL) :=
    (cap.fanout rows).fanout parallelSitesProgram
  let folded : Program _ (ℕ × (List ℕ × List ℕ))
      Source Capped :=
    (cappedThreadFold Rows N parallelStepProgram ([], [])).comp
      prepared
  exact (projectSecond U Rows).comp folded

/-- The physical fold prints the exact numeric tables of the
certified all-edge parallel map for every supplied unary count. -/
theorem parallelAllTablesProgram_correct
    (input : PlanarPottsInput) (k : ℕ) :
    parallelAllTablesProgram.run (k, numericPottsTables input) =
      numericPottsTables
        (parallelThickenAllPlanarPottsInput input k) := by
  change ((cappedThreadFold Rows N parallelStepProgram
    ([], [])).run
      (((physicalMonomialBudget Source 1000 4).run
        (k, numericPottsTables input), numericPottsTables input),
        parallelSitesProgram.run (k, numericPottsTables input))).2 = _
  rw [physicalMonomialBudget_run, parallelSitesProgram_run]
  rw [cappedThreadFold_run_of_prefixBound]
  · simp only [foldWords_eq_stateAfter,
      parallelStep_stateAfter,
      numericSeriesSites_correct]
    exact parallelNumericRun_correct input k
  · intro consumed remaining hsplit
    exact parallelAllTables_prefixSize_le_source input k
      consumed remaining hsplit

/-- Convert the all-edge output rows to official count and table fields. -/
noncomputable def parallelAllFieldsProgram :
    Program (ℕ × (List ℕ × List ℕ)) (ℕ × List ℕ)
      Source (prodBitEncoding N NL) := by
  let rotationField := projectFirst NL NL
  let pairingField := projectSecond NL NL
  let count := (lengthFramedList N).comp rotationField
  let joined := (appendFramedList N).comp (rotationField.fanout pairingField)
  exact (count.fanout joined).comp parallelAllTablesProgram

@[simp] theorem parallelAllFieldsProgram_run
    (k : ℕ) (tables : List ℕ × List ℕ) :
    parallelAllFieldsProgram.run (k, tables) =
      let result := parallelAllTablesProgram.run (k, tables)
      (result.1.length, result.1 ++ result.2) := rfl

/-- The official fields agree with the certified plane-map output. -/
theorem parallelAllFieldsProgram_correct
    (input : PlanarPottsInput) (k : ℕ) :
    parallelAllFieldsProgram.run (k, numericPottsTables input) =
      numericPottsPublicFields
        (parallelThickenAllPlanarPottsInput input k) := by
  rw [parallelAllFieldsProgram_run,
    parallelAllTablesProgram_correct]
  simp [numericPottsPublicFields,
    numericPottsTables_rotation_length]

end Undec.Core.Holant.Problem.Potts
