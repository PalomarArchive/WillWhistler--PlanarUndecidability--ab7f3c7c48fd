module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHalfMatrixCellPowerProgram
public import Undec.Core.Holant.Problem.PlanarThreeColouringFusedAnchorGraphReduction
public import Undec.Core.Holant.Problem.PlanarThreeColouringsVariableFactorBridge
public import Undec.Core.Holant.Complexity.Structured.NaturalMultiplication
public import Mathlib.Tactic

/-!
# Conditional recovery with a factor for every physical crossing cell

The fused-anchor formula writer has six graph colour frames. The
half-matrix schedule has one crossing box per printed cell. If a future
planarizer proves a factor of two per box on that source graph family,
the product of six and the source-paid cell power is already an exact
standard-TM2 recovery divisor. The graph-to-plane compiler and its count
equation remain explicit inputs.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PlanarThreeColouringsHalfMatrixFactorBridge

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Reduction.Exact
open NumberedThreeColouringHalfMatrixCellPowerProgram

local notation "N" => natBitEncoding
local notation "S" =>
  PositiveOneInThreeHardness.targetEncoding
local notation "G" => numberedThreeColouringBitEncoding
local notation "P" => pottsInputBitEncoding

/-- Print the half-matrix factor from the formula's actual typed graph
word, rather than from an unframed binary exponent. -/
noncomputable def sourceCellPower :
    Program PositiveOneInThreeCNF ℕ S N :=
  graphCellPower.comp positiveOneInThreeToFusedAnchorGraph

@[simp] theorem sourceCellPower_run
    (formula : PositiveOneInThreeCNF) :
    sourceCellPower.run formula =
      graphCellPower.run (fusedAnchorNumberedGraph formula) := by
  simp [sourceCellPower]

/-- The sixfold source colour frame and the factor-two-per-cell power
are multiplied by a checked binary arithmetic program. -/
noncomputable def sourceTotalFactor :
    Program PositiveOneInThreeCNF ℕ S N :=
  multiplication.comp
    ((constant S N 6).fanout sourceCellPower)

@[simp] theorem sourceTotalFactor_run
    (formula : PositiveOneInThreeCNF) :
    sourceTotalFactor.run formula =
      6 * graphCellPower.run (fusedAnchorNumberedGraph formula) := by
  simp [sourceTotalFactor]

theorem sourceTotalFactor_positive
    (formula : PositiveOneInThreeCNF) :
    0 < sourceTotalFactor.run formula := by
  rw [sourceTotalFactor_run]
  have hcell := graphCellPower_positive (fusedAnchorNumberedGraph formula)
  omega

/-- Binary output length is bounded explicitly by the number of
printed crossing-cell frames, then by the public graph's unary width. -/
theorem sourceTotalFactor_output_bits_le
    (formula : PositiveOneInThreeCNF) :
    (N).size (sourceTotalFactor.run formula) ≤
      (fusedAnchorNumberedGraph formula).vertexCount *
        (fusedAnchorNumberedGraph formula).vertexCount + 4 := by
  rw [sourceTotalFactor_run]
  have hmul := natBitEncoding_size_mul_le 6
    (graphCellPower.run (fusedAnchorNumberedGraph formula))
  have hcell := graphCellPower_output_bits_le_square
    (fusedAnchorNumberedGraph formula)
  change natBitEncoding.size
    (graphCellPower.run (fusedAnchorNumberedGraph formula)) ≤
      (fusedAnchorNumberedGraph formula).vertexCount *
        (fusedAnchorNumberedGraph formula).vertexCount + 1 at hcell
  change natBitEncoding.size
    (6 * graphCellPower.run (fusedAnchorNumberedGraph formula)) ≤ _
  have hsix : natBitEncoding.size 6 = 3 := by decide
  omega

/-- A fully source-level quadratic bit bound: the public formula word
contains unary variable and clause frames, so its length pays for every
crossing-cell marker and hence the divisor's binary output. -/
theorem sourceTotalFactor_output_bits_le_source
    (formula : PositiveOneInThreeCNF) :
    (N).size (sourceTotalFactor.run formula) ≤
      (3 + 6 * formula.encode.length) ^ 2 + 4 := by
  have hvertex :
      (fusedAnchorNumberedGraph formula).vertexCount ≤
        3 + 6 * formula.encode.length := by
    rw [fusedAnchorNumberedGraph_vertexCount]
    have hv := formula.varCount_le_encode_length
    have hc : formula.clauses.length ≤ formula.encode.length := by
      have h := list_length_le_encodeList_length
        PositiveOneInThreeCNF.encodeClause formula.clauses
      calc
        formula.clauses.length ≤
            (encodeList PositiveOneInThreeCNF.encodeClause formula.clauses).length := h
        _ ≤ formula.encode.length := by
          simp [PositiveOneInThreeCNF.encode, encodePair_length]
    omega
  calc
    (N).size (sourceTotalFactor.run formula) ≤
        (fusedAnchorNumberedGraph formula).vertexCount *
          (fusedAnchorNumberedGraph formula).vertexCount + 4 :=
      sourceTotalFactor_output_bits_le formula
    _ ≤ (3 + 6 * formula.encode.length) ^ 2 + 4 := by
      nlinarith

theorem sourceTotalFactor_polytime :
    Undec.Core.Holant.Complexity.PolytimeComputable
      S N sourceTotalFactor.run :=
  sourceTotalFactor.polytime

theorem sourceTotalFactor_outputSize :
    Undec.Core.Holant.Complexity.PolynomialOutputSize
      S N sourceTotalFactor.run :=
  sourceTotalFactor.outputSize

/-- Conditional single-query recovery. The premise is the precise
factor-two count law for the *actual* schedule on fused-anchor graphs. -/
noncomputable def sourceCellFactorRecovery
    (planarizer : Program NumberedThreeColouringGraph
      PlanarPottsInput G P)
    (hcount : ∀ formula : PositiveOneInThreeCNF,
      planarThreeColouringCount
        (planarizer.run (fusedAnchorNumberedGraph formula)) =
          graphCellPower.run (fusedAnchorNumberedGraph formula) *
            (fusedAnchorNumberedGraph formula).count) :
    ProgramRecovery S P N N
      PositiveOneInThreeCNF.count planarThreeColouringCount :=
  positiveOneInThreeVariableFactorRecovery
    (planarizer.comp positiveOneInThreeToFusedAnchorGraph)
    sourceTotalFactor sourceTotalFactor_positive (by
      intro formula
      rw [Program.comp_run, positiveOneInThreeToFusedAnchorGraph_run,
        hcount formula, sourceTotalFactor_run,
        fusedAnchorNumberedGraph_count]
      ac_rfl)

/-- The named planar sharp-#P-complete anchor follows once the
source-paid physical planarizer proves its exact graph count equation. -/
theorem planarThreeColouringsSharpPComplete_of_halfMatrixFactor
    (planarizer : Program NumberedThreeColouringGraph
      PlanarPottsInput G P)
    (hcount : ∀ formula : PositiveOneInThreeCNF,
      planarThreeColouringCount
        (planarizer.run (fusedAnchorNumberedGraph formula)) =
          graphCellPower.run (fusedAnchorNumberedGraph formula) *
            (fusedAnchorNumberedGraph formula).count) :
    PlanarThreeColouringsSharpPComplete :=
  planarThreeColouringsSharpPComplete_of_positiveOneInThreeRecovery
    (sourceCellFactorRecovery planarizer hcount)

end Undec.Core.Holant.Problem.PlanarThreeColouringsHalfMatrixFactorBridge
