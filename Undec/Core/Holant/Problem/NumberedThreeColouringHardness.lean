module

public import Undec.Core.Holant.Problem.PlanarThreeColouringFusedAnchorNumberedGraph
public import Undec.Core.Holant.Problem.PlanarThreeColouringsSixFactorBridge
public import Undec.Core.Holant.Problem.CountingOneInThreeHardness

/-!
# The unrestricted numbered-graph counting anchor

The finite fused-anchor graph has six colour frames per satisfying
positive one-in-three assignment. This module isolates the remaining
computational obligation: an actual polynomial-time public-word writer
for that graph. A word-size bound alone is not a machine, so the
theorems below retain the writer as an explicit input.

The resulting #P-hardness is for unrestricted numbered graph inputs.
Planar maps require a separate costed, count-correct planarizer.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Reduction.Exact
open Undec.Core.Holant.Statement

local notation "S" =>
  PositiveOneInThreeHardness.targetEncoding
local notation "N" => natBitEncoding

/-- The complete numbered graph word is the public input to the
unrestricted graph-counting problem. -/
noncomputable def numberedThreeColouringBitEncoding :
    BitEncoding NumberedThreeColouringGraph :=
  bitizedEncoding NumberedThreeColouringGraph.encode
    NumberedThreeColouringGraph.encode_injective

/-- An actual costed source-to-graph writer gives an exact recovery
reduction; the recovery machine divides by the global frame count. -/
noncomputable def positiveOneInThreeToNumberedRecovery
    (writer : Program PositiveOneInThreeCNF
      NumberedThreeColouringGraph S
      numberedThreeColouringBitEncoding)
    (hwrites : ∀ formula,
      writer.run formula = fusedAnchorNumberedGraph formula) :
    ProgramRecovery S numberedThreeColouringBitEncoding N N
      PositiveOneInThreeCNF.count
      NumberedThreeColouringGraph.count where
  transformProgram := writer
  recoverProgram := positiveOneInThreeSixRecoverProgram
  correct formula := by
    rw [positiveOneInThreeSixRecoverProgram_run,
      hwrites formula, fusedAnchorNumberedGraph_count]
    exact Nat.mul_div_cancel_left
      (PositiveOneInThreeCNF.count formula) (by omega)

/-- Sharp-#P-hardness of the complete unrestricted numbered input
class, using a single query and a polynomial-time recovery machine. -/
def NumberedThreeColouringsSharpPHard : Prop :=
  ∀ problem : CountingProblem,
    Nonempty (ProgramRecovery bitstringEncoding
      numberedThreeColouringBitEncoding N N
      problem.count NumberedThreeColouringGraph.count)

/-- The exact fused-anchor writer is the only missing premise for
unrestricted numbered-graph sharp-#P-hardness. -/
theorem numberedThreeColouringsSharpPHard_of_writer
    (writer : Program PositiveOneInThreeCNF
      NumberedThreeColouringGraph S
      numberedThreeColouringBitEncoding)
    (hwrites : ∀ formula,
      writer.run formula = fusedAnchorNumberedGraph formula) :
    NumberedThreeColouringsSharpPHard := by
  intro problem
  obtain ⟨initial⟩ :=
    PositiveOneInThreeHardness.positiveOneInThreeSharpPComplete
      problem
  exact ⟨ProgramRecovery.precomposeParsimonious
    (positiveOneInThreeToNumberedRecovery writer hwrites) initial⟩

end Undec.Core.Holant.Problem
