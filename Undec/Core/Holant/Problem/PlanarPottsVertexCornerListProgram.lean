module

public import Undec.Core.Holant.Problem.CountingOneInThreeCrossoverNumericScheduleBound
public import Undec.Core.Holant.Problem.PlanarPottsVertexCornerWordProgram
public import Undec.Core.Holant.Complexity.Structured.CappedThreadFold
public import Undec.Core.Holant.Complexity.Structured.PhysicalMonomialBudget
public import Undec.Core.Holant.Source.MapFiniteCornerJoinSafeWalk
public import Mathlib.Tactic

/-!
# Source-paid finite sequence of numbered vertex-corner joins

A standard-TM2 capped fold applies the same numeric corner update at
each supplied pair. Every update merely exchanges two old successors,
so the initial table itself pays for a uniform quadratic state cap.
The exactness theorem does not assume that later joins are planar.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Source
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Complexity.TM2ThreadedListFold
open CrossoverNumericScheduleBound

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Rows" => prodBitEncoding NL NL
local notation "Sites" => prodBitEncoding N N
local notation "Source" => prodBitEncoding Rows (listBitEncoding Sites)
local notation "Capped" => prodBitEncoding unaryNatBitEncoding Rows

noncomputable def vertexCornerListNumericStepProgram :
    Program ((List ℕ × List ℕ) × (ℕ × ℕ))
      (List ℕ × List ℕ) (prodBitEncoding Rows Sites) Rows :=
  joinVertexTables.comp (swapProduct Rows Sites)

@[simp] theorem vertexCornerListNumericStepProgram_run
    (tables : List ℕ × List ℕ) (sites : ℕ × ℕ) :
    vertexCornerListNumericStepProgram.run (tables, sites) =
      joinVertexNumericTables sites.1 sites.2 tables := by
  change joinVertexTables.run (sites, tables) = _
  exact joinVertexTables_run sites.1 sites.2 tables

private theorem vertexCornerListNumericFold_bound
    (initial : List ℕ × List ℕ)
    (sites : List (ℕ × ℕ)) (limit : ℕ)
    (hinitial : TableBound initial limit) :
    TableBound
      (stateAfter vertexCornerListNumericStepProgram.run initial sites)
      limit := by
  induction sites generalizing initial with
  | nil => simpa [stateAfter] using hinitial
  | cons site rest ih =>
      have hnext : TableBound
          (vertexCornerListNumericStepProgram.run (initial, site))
          limit := by
        rw [vertexCornerListNumericStepProgram_run]
        exact joinVertexNumericTables_bound initial limit site.1 site.2
          hinitial
      simpa [stateAfter] using
        ih (vertexCornerListNumericStepProgram.run (initial, site)) hnext

private theorem vertexCornerList_prefixSize_le_source
    (code : MapCode) (sites : List (ℕ × ℕ))
    (consumed remaining : List (ℕ × ℕ))
    (_hsplit : sites = consumed ++ remaining) :
    (Rows).size
        (stateAfter vertexCornerListNumericStepProgram.run
          (rawPottsTables code) consumed) ≤
      100 * ((Source).size (rawPottsTables code, sites) + 1) ^ 2 := by
  let sourceSize := (Source).size (rawPottsTables code, sites)
  have hbounded := vertexCornerListNumericFold_bound
    (rawPottsTables code) consumed code.dartCount
    (rawPottsTables_bound code)
  have hsize := hbounded.size_le
  have hrow : code.dartCount ≤
      (NL).size (rawPottsTables code).1 := by
    simpa [rawPottsTables] using
      (length_le_listBitEncodingSize N (rawPottsTables code).1)
  have hsource : code.dartCount ≤ sourceSize := by
    simp only [sourceSize, prodBitEncoding_size] at *
    have hrows : (Rows).size (rawPottsTables code) =
        2 * (NL).size (rawPottsTables code).1 + 1 +
          (NL).size (rawPottsTables code).2 := by
      simp only [prodBitEncoding_size]
    omega
  have hquadratic :
      8 * (code.dartCount + 1) ^ 2 ≤
        100 * (sourceSize + 1) ^ 2 := by
    have hmono : (code.dartCount + 1) ^ 2 ≤
        (sourceSize + 1) ^ 2 := by gcongr
    nlinarith
  exact hsize.trans hquadratic

/-- Total all-input polynomial-time numeric table writer. Its cap is
computed from the complete framed source packet; malformed inputs
may trigger the reset branch. -/
noncomputable def vertexCornerListCappedTablesProgram :
    Program ((List ℕ × List ℕ) × List (ℕ × ℕ))
      (List ℕ × List ℕ) Source Rows := by
  let cap : Program _ ℕ Source unaryNatBitEncoding :=
    physicalMonomialBudget Source 100 2
  let initial : Program _ (List ℕ × List ℕ) Source Rows :=
    projectFirst Rows (listBitEncoding Sites)
  let entries : Program _ (List (ℕ × ℕ)) Source
      (listBitEncoding Sites) :=
    projectSecond Rows (listBitEncoding Sites)
  let prepared : Program _ ((ℕ × (List ℕ × List ℕ)) ×
      List (ℕ × ℕ)) Source
      (prodBitEncoding Capped (listBitEncoding Sites)) :=
    (cap.fanout initial).fanout entries
  let folded : Program _ (ℕ × (List ℕ × List ℕ)) Source Capped :=
    (cappedThreadFold Rows Sites vertexCornerListNumericStepProgram
      ([], [])).comp prepared
  exact (projectSecond unaryNatBitEncoding Rows).comp folded

/-- For raw tables of any finite map, the source-derived cap never
resets; the machine returns the literal numeric corner-join fold. -/
theorem vertexCornerListCappedTablesProgram_raw
    (code : MapCode) (sites : List (ℕ × ℕ)) :
    vertexCornerListCappedTablesProgram.run
        (rawPottsTables code, sites) =
      sites.foldl (fun tables site =>
        joinVertexNumericTables site.1 site.2 tables)
        (rawPottsTables code) := by
  let cap := 100 * ((Source).size
    (rawPottsTables code, sites) + 1) ^ 2
  change ((cappedThreadFold Rows Sites
    vertexCornerListNumericStepProgram ([], [])).run
      ((cap, rawPottsTables code), sites)).2 = _
  rw [cappedThreadFold_run_of_prefixBound]
  · simp [foldWords, vertexCornerListNumericStepProgram_run]
  · intro consumed remaining hsplit
    exact vertexCornerList_prefixSize_le_source
      code sites consumed remaining hsplit

/-- A typed fixed-carrier list of corner joins has exactly the
rotation/pairing rows obtained by folding the numeric operation. -/
theorem vertexCornerListNumericFold_raw
    {n : ℕ} (state : FixedDartMap n)
    (hwell : state.val.WellFormed)
    (sites : List (Fin n × Fin n)) :
    (sites.map fun site => (site.1.val, site.2.val)).foldl
        (fun tables site =>
          joinVertexNumericTables site.1 site.2 tables)
        (rawPottsTables state.val) =
      rawPottsTables (state.joinFold sites).val := by
  induction sites generalizing state with
  | nil => rfl
  | cons site rest ih =>
      simp only [List.map_cons, List.foldl_cons,
        FixedDartMap.joinFold]
      have hstep := joinVertexNumericTables_raw_any state.val hwell
        (Fin.cast state.property.symm site.1)
        (Fin.cast state.property.symm site.2)
      simp only [Fin.val_cast] at hstep
      rw [hstep]
      exact ih (state.join site) (state.join_wellFormed hwell site)

end Undec.Core.Holant.Problem.Potts
