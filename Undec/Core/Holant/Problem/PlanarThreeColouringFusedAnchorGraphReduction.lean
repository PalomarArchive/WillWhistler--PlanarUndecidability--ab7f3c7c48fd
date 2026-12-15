module

public import Undec.Core.Holant.Problem.PlanarThreeColouringFusedAnchorGraphWriter
public import Undec.Core.Holant.Problem.NumberedThreeColouringHardness
public import Undec.Core.Holant.Complexity.EncodingTransport

/-!
# Costed reduction to unrestricted numbered graph three-colourings

The source-paid writer produces exactly the public graph word. The
representation transport below therefore reuses its same standard-TM2
machine to produce a typed numbered graph. The sixfold colour-frame
count is removed by the separately proved exact recovery program.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Statement

/-- The exact graph-word writer as a typed polynomial-time graph
transformation. The input and output encodings are the two official
public problem encodings. -/
noncomputable def positiveOneInThreeToFusedAnchorGraph :
    Program PositiveOneInThreeCNF NumberedThreeColouringGraph
      PositiveOneInThreeHardness.targetEncoding
      numberedThreeColouringBitEncoding := by
  let graph := fusedAnchorNumberedGraph
  have houtput (formula : PositiveOneInThreeCNF) :
      alphabetWordBitEncoding.encode
          (FusedAnchorGraphWriter.typedGraphWord.run formula) =
        numberedThreeColouringBitEncoding.encode (graph formula) := by
    rw [FusedAnchorGraphWriter.typedGraphWord_run]
    rfl
  exact {
    run := graph
    outputSize := PolynomialOutputSize.transport_encoding
      id graph (fun _ => rfl) houtput
        FusedAnchorGraphWriter.typedGraphWord.outputSize
    polytime := PolytimeComputable.transport_encoding
      id graph (fun _ => rfl) houtput
        FusedAnchorGraphWriter.typedGraphWord.polytime }

@[simp] theorem positiveOneInThreeToFusedAnchorGraph_run
    (formula : PositiveOneInThreeCNF) :
    positiveOneInThreeToFusedAnchorGraph.run formula =
      fusedAnchorNumberedGraph formula := rfl

/-- The unrestricted numbered-graph three-colouring counting problem
is sharp-#P-hard by an actual one-query polynomial-time reduction. -/
theorem numberedThreeColouringsSharpPHard :
    NumberedThreeColouringsSharpPHard :=
  numberedThreeColouringsSharpPHard_of_writer
    positiveOneInThreeToFusedAnchorGraph
    positiveOneInThreeToFusedAnchorGraph_run

end Undec.Core.Holant.Problem
