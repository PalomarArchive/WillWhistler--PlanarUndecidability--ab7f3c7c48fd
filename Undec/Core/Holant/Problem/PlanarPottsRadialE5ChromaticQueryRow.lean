module

public import Undec.Core.Holant.Problem.PlanarPottsRadialE5WordBound
public import Undec.Core.Holant.Problem.PlanarPottsSeriesSampleQueryList
public import Undec.Core.Holant.Complexity.Structured.PhysicalMonomialBudget

/-!
# Chromatic series queries on the red-subdivided radial map

A unary width predecessor is incremented before printing the exact
red-subdivided plane input. The existing all-edge series query row then
provides chromatic samples for Potts coefficient recovery.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Problem.Potts

local notation "P" => pottsInputBitEncoding
local notation "U" => unaryNatBitEncoding
private abbrev B := alphabetWordBitEncoding
local notation "SourceWidth" => prodBitEncoding P U

private noncomputable def radialE5IncrementWidthProgram :
    Program (PlanarPottsInput × ℕ) (PlanarPottsInput × ℕ)
      SourceWidth SourceWidth :=
  successorUnary.mapSecond P

private noncomputable def radialE5PositiveWordFunction :
    (PlanarPottsInput × ℕ) → List Alphabet :=
  radialSourceE5WordProgram.run ∘
    radialE5IncrementWidthProgram.run

local notation "radialE5PositiveTargetFunction" =>
  (fun pair : PlanarPottsInput × ℕ =>
    radialSourceE5Input (Prod.fst pair) (Prod.snd pair + 1) (Nat.succ_pos (Prod.snd pair)))

private theorem radialE5PositiveWord_encode
    (pair : PlanarPottsInput × ℕ) :
    B.encode (radialE5PositiveWordFunction pair) =
      (P).encode (radialE5PositiveTargetFunction pair) := by
  rcases pair with ⟨source, predecessor⟩
  simp only [radialE5PositiveWordFunction,
    radialE5IncrementWidthProgram, Function.comp_apply,
    Program.mapSecond_run, successorUnary_run]
  rw [radialSourceE5WordProgram_correct
    source (predecessor + 1) (Nat.succ_pos _)]
  rfl

private theorem radialE5PositiveWord_outputSize :
    PolynomialOutputSize SourceWidth B
      radialE5PositiveWordFunction :=
  radialSourceE5WordProgram_outputSize.comp
    radialE5IncrementWidthProgram.outputSize

private theorem radialE5PositiveWord_polytime :
    PolytimeComputable SourceWidth B
      radialE5PositiveWordFunction :=
  PolytimeComputable.comp
    radialSourceE5WordProgram_polytime
    radialE5IncrementWidthProgram.polytime
    radialE5IncrementWidthProgram.outputSize

/-- The source map and unary width predecessor produce the certified
red-subdivided radial input in standard-TM2 polynomial time. -/
noncomputable def radialSourceE5PositiveMapProgram :
    Program (PlanarPottsInput × ℕ) PlanarPottsInput SourceWidth P where
  run := radialE5PositiveTargetFunction
  outputSize := by
    exact PolynomialOutputSize.transport_encoding
      id radialE5PositiveTargetFunction
      (by intro _; rfl)
      (by intro pair; exact radialE5PositiveWord_encode pair)
      radialE5PositiveWord_outputSize
  polytime := by
    exact PolytimeComputable.transport_encoding
      id radialE5PositiveTargetFunction
      (by intro _; rfl)
      (by intro pair; exact radialE5PositiveWord_encode pair)
      radialE5PositiveWord_polytime

@[simp] theorem radialSourceE5PositiveMapProgram_run
    (source : PlanarPottsInput) (predecessor : ℕ) :
    radialSourceE5PositiveMapProgram.run (source, predecessor) =
      radialSourceE5Input source (predecessor + 1)
        (Nat.succ_pos _) := rfl

/-- Certified chromatic queries on the red-subdivided radial map. -/
noncomputable def radialE5ChromaticQueryRowProgram :
    Program (PlanarPottsInput × ℕ) (List PlanarPottsInput)
      SourceWidth (listBitEncoding P) :=
  seriesSampleQueryListProgram.comp radialSourceE5PositiveMapProgram

theorem radialE5ChromaticQueryRowProgram_run
    (source : PlanarPottsInput) (predecessor : ℕ) :
    radialE5ChromaticQueryRowProgram.run (source, predecessor) =
      seriesSampleQueryListProgram.run
        (radialSourceE5Input source (predecessor + 1)
          (Nat.succ_pos _)) := by
  simp [radialE5ChromaticQueryRowProgram]

end Undec.Core.Holant.Problem
