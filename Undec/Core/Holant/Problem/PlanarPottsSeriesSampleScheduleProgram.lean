module

public import Undec.Core.Holant.Problem.PlanarPottsSeriesScheduleProgram

/-!
# Source-paid variable-length Potts series site schedule

The unary path-extension count is part of the physical input. The
program enumerates the smaller-dart edge sites of the original map
and repeats each site exactly that many times. This is the schedule
for one fixed-scalar interpolation sample.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Rows" => prodBitEncoding NL NL
local notation "U" => unaryNatBitEncoding
local notation "Input" => prodBitEncoding Rows U

/-- Standard-TM2 schedule for a unary supplied series count. -/
noncomputable def seriesSampleSitesProgram :
    Program ((List ℕ × List ℕ) × ℕ) (List ℕ)
      Input NL := by
  let rows : Program _ (List ℕ × List ℕ) Input Rows :=
    projectFirst Rows U
  let count : Program _ ℕ Input U := projectSecond Rows U
  let repeatCount := projectFirst U N
  let site := projectSecond U N
  let singleton := (singletonFramedList N).comp site
  let repeatSampleSite := (repeatFramedListByUnary N).comp (singleton.fanout repeatCount)
  let representatives := seriesRepresentativesProgram.comp rows
  exact (flattenFramedList N).comp
    ((retainedWordRow repeatSampleSite).comp
      (count.fanout representatives))

@[simp] theorem seriesSampleSitesProgram_run
    (rotation pairing : List ℕ) (k : ℕ) :
    seriesSampleSitesProgram.run ((rotation, pairing), k) =
      numericSeriesSites pairing k := by
  simp [seriesSampleSitesProgram, numericSeriesSites, List.flatMap]

end Undec.Core.Holant.Problem.Potts
