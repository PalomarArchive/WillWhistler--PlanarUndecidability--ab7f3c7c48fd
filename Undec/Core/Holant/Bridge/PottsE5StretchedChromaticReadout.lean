module

public import Undec.Core.Holant.Problem.PlanarPottsRadialE5ChromaticQueryRow
public import Undec.Core.Holant.Bridge.PottsE5FlowReadoutProgram

/-!
# Exact flow coefficient from stretched radial chromatic queries

The same red-subdivided radial map is used both to print the query row
and to select the flow coefficient. This is a polynomial-time TM2
program for each fixed presentation.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.Potts
open Undec.Core.Holant.Complexity.Structured

local notation "P" => pottsInputBitEncoding
local notation "U" => unaryNatBitEncoding
local notation "L" => listBitEncoding unitBitEncoding
local notation "Answers" => listBitEncoding natBitEncoding
local notation "SourceWidth" => prodBitEncoding P U
local notation "Input" => prodBitEncoding SourceWidth Answers

/-- The source and unary predecessor print every physical argument of
the fixed-`q` coefficient readout. The remaining input is the exact
ordered chromatic answer row. -/
noncomputable def radialE5StretchedChromaticReadoutProgram
    (q : ℕ) (presentation : Presentation q) :
    Program ((PlanarPottsInput × ℕ) × List ℕ) ℚ
      Input ratBitEncoding := by
  let sourceWidth : Program _ (PlanarPottsInput × ℕ)
      Input SourceWidth := projectFirst SourceWidth Answers
  let answers : Program _ (List ℕ) Input Answers :=
    projectSecond SourceWidth Answers
  let source : Program _ PlanarPottsInput SourceWidth P :=
    projectFirst P U
  let predecessor : Program _ ℕ SourceWidth U :=
    projectSecond P U
  let width : Program _ (List Unit) SourceWidth L :=
    unaryMarkers.comp (successorUnary.comp predecessor)
  let widthSource := (width.fanout source).comp sourceWidth
  let output := radialSourceE5PositiveMapProgram.comp sourceWidth
  let outputAnswers := output.fanout answers
  exact (pottsE5FlowReadoutProgram q presentation).comp
    (widthSource.fanout outputAnswers)

theorem radialE5StretchedChromaticReadoutProgram_run
    (q : ℕ) (presentation : Presentation q)
    (source : PlanarPottsInput) (predecessor : ℕ)
    (answers : List ℕ) :
    (radialE5StretchedChromaticReadoutProgram q presentation).run
      ((source, predecessor), answers) =
      (pottsE5FlowReadoutProgram q presentation).run
        ((List.replicate (predecessor + 1) (), source),
          (radialSourceE5Input source
            (predecessor + 1) (Nat.succ_pos _), answers)) := by
  simp [radialE5StretchedChromaticReadoutProgram, unaryMarkers]

/-- Genuine chromatic answers to the stretched radial series row
recover its intrinsic flow-support coefficient at the selected degree. -/
theorem radialE5StretchedChromaticReadoutProgram_correct
    (q : ℕ) (hq : 4 ≤ q) (presentation : Presentation q)
    (source : PlanarPottsInput) (predecessor : ℕ) :
    (radialE5StretchedChromaticReadoutProgram q presentation).run
      ((source, predecessor),
        (radialE5ChromaticQueryRowProgram.run
          (source, predecessor)).map (planarQColouringCount q)) =
      ((flowSupportPolynomial (q : ℤ)
        (planarPottsEdgeRepresentatives
          (radialSourceE5Input source
            (predecessor + 1) (Nat.succ_pos _)).val)
        (planarPottsSubsetGraphicRank
          (radialSourceE5Input source
            (predecessor + 1) (Nat.succ_pos _)))).coeff
          (pottsE5FlowTargetDegree (predecessor + 1)
            source.val.edgeCount) : ℚ) := by
  rw [radialE5StretchedChromaticReadoutProgram_run,
    radialE5ChromaticQueryRowProgram_run]
  exact pottsE5FlowReadoutProgram_correct q hq presentation
    (predecessor + 1) source
    (radialSourceE5Input source
      (predecessor + 1) (Nat.succ_pos _))

end Undec.Core.Holant.Bridge
