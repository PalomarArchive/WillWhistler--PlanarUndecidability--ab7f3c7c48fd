module

public import Undec.Core.Holant.Problem.PlanarPottsParallelNumericRun
public import Undec.Core.Holant.Problem.PlanarPottsSeriesScheduleProgram

/-!
# Source-paid variable-count schedule for parallel thickening

The unary repetition count is part of the physical input. The source
pairing row pays for the representative scan, and each unary marker
pays for one copy of each retained original edge site.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Rows" => prodBitEncoding NL NL
local notation "U" => unaryNatBitEncoding
local notation "Source" => prodBitEncoding U Rows

/-- Standard-TM2 grouped site schedule for a supplied unary number
of additional parallel copies per original paired edge. -/
noncomputable def parallelSitesProgram :
    Program (ℕ × (List ℕ × List ℕ)) (List ℕ) Source NL := by
  let count : Program _ ℕ Source U := projectFirst U Rows
  let rows : Program _ (List ℕ × List ℕ) Source Rows :=
    projectSecond U Rows
  let repeatCount := projectFirst U N
  let site := projectSecond U N
  let singleton := (singletonFramedList N).comp site
  let repeatParallelSite := (repeatFramedListByUnary N).comp (singleton.fanout repeatCount)
  let sites := seriesRepresentativesProgram.comp rows
  exact (flattenFramedList N).comp
    ((retainedWordRow repeatParallelSite).comp
      (count.fanout sites))

@[simp] theorem parallelSitesProgram_run
    (k : ℕ) (rotation pairing : List ℕ) :
    parallelSitesProgram.run (k, (rotation, pairing)) =
      numericSeriesSites pairing k := by
  simp [parallelSitesProgram, numericSeriesSites, List.flatMap]

end Undec.Core.Holant.Problem.Potts
