module

public import Undec.Core.Holant.Problem.PlanarPottsSeriesSampleWordProgram
public import Undec.Core.Holant.Problem.PlanarPottsParallelSamplePublicMachine

/-!
# Binary-index public source to a certified series plane-map word

The binary index is converted to unary only up to a bound paid for
by the actual source word. Every index in the interpolation row is
inside this bound, so the resulting query is the exact all-edge
series subdivision with that many inserted vertices per edge.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "B" => alphabetWordBitEncoding
local notation "P" => pottsInputBitEncoding
local notation "Input" => prodBitEncoding P N

local notation "seriesSampleBoundProgram" =>
  Program.comp successorUnary (physicalEncodingSizeUnary P)

@[simp] private theorem seriesSampleBoundProgram_run
    (input : PlanarPottsInput) :
    (seriesSampleBoundProgram).run input =
      3 * (encodePlanarPottsInput input).length + 1 := by
  simp [pottsInputBitEncoding]

/-- The binary index is clamped to the source-paid sample budget
before it becomes a unary count. -/
local notation "seriesSampleCountProgram" =>
  Program.comp boundedBinaryToUnary
    (Program.fanout (projectSecond P N)
      (Program.comp seriesSampleBoundProgram (projectFirst P N)))

@[simp] private theorem seriesSampleCountProgram_run
    (input : PlanarPottsInput) (k : ℕ) :
    (seriesSampleCountProgram).run (input, k) =
      min k (3 * (encodePlanarPottsInput input).length + 1) := by
  simp

/-- Standard-TM2 public series query writer for a source map and a
binary sample index. Its total run has a source-paid clamp. -/
noncomputable def seriesSamplePublicWordProgram :
    Program (PlanarPottsInput × ℕ) (List Alphabet) Input B := by
  let source : Program _ PlanarPottsInput Input P :=
    projectFirst P N
  let rows := parallelSourceRowsProgram.comp source
  exact seriesSampleAllWordProgram.comp
    (rows.fanout seriesSampleCountProgram)

theorem seriesSamplePublicWordProgram_run
    (input : PlanarPottsInput) (k : ℕ) :
    seriesSamplePublicWordProgram.run (input, k) =
      encodePlanarPottsInput
        (seriesSubdivideAllPlanarPottsInput input
          (min k
            (3 * (encodePlanarPottsInput input).length + 1))) := by
  change seriesSampleAllWordProgram.run
    (parallelSourceRowsProgram.run input,
      (seriesSampleCountProgram).run (input, k)) = _
  rw [seriesSampleCountProgram_run,
    parallelSourceRowsProgram_run,
    seriesSampleAllWordProgram_correct]

theorem seriesSamplePublicWordProgram_correct
    (input : PlanarPottsInput) (k : ℕ)
    (hk : k ≤ 3 * (encodePlanarPottsInput input).length + 1) :
    seriesSamplePublicWordProgram.run (input, k) =
      encodePlanarPottsInput
        (seriesSubdivideAllPlanarPottsInput input k) := by
  rw [seriesSamplePublicWordProgram_run, min_eq_left hk]

end Undec.Core.Holant.Problem.Potts
