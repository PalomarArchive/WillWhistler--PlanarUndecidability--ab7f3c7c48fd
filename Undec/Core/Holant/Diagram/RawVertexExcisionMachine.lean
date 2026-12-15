module

public import Undec.Core.Holant.Complexity.TM2.BinaryVertexExcisionRecord.Router
public import Undec.Core.Holant.Diagram.RawVertexExcisionComplexity

/-!
# Standard finite bit machine for total raw vertex excision

The arbitrary-word record router is a composed finite TM2.  Canonical raw
shape records and vertex indices have exactly the same public input and
output bytes as the router's word-level view.  The two representation
equalities proved in `RawVertexExcisionComplexity` therefore transport the
router witness directly to total raw shape excision, including malformed
tables and out-of-range requests.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.RawShapeCode

/-- Total raw vertex excision is computed in polynomial time by a finite
standard TM2 under its exact public input and output encodings. -/
theorem exciseVertex_polytime :
    Undec.Core.Holant.Complexity.PolytimeComputable
      exciseVertexInputBitEncoding bitEncoding
      exciseVertexFromInput := by
  exact Undec.Core.Holant.Complexity.PolytimeComputable.transport_encoding
    vertexExcisionRecordWords
    exciseVertexFromInput
    vertexExcisionRecordWords_input_encode
    vertexExcisionRecordWords_output_encode
    Complexity.TM2BinaryVertexExcisionRecord.exciseVertex_polytime

/-- Proof-carrying raw constructor for subsequent typed encoding bridges. -/
noncomputable def exciseVertexProgram :
    Undec.Core.Holant.Complexity.Structured.Program
      ExciseVertexInput RawShapeCode
      exciseVertexInputBitEncoding bitEncoding where
  run := exciseVertexFromInput
  outputSize := exciseVertex_polynomialOutputSize
  polytime := exciseVertex_polytime

end Undec.Core.Holant.Diagram.RawShapeCode
