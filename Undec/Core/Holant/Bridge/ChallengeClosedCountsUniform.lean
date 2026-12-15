module

public import Undec.Core.Holant.Bridge.ChallengeClosedArityUniform
public import Undec.Core.Holant.Complexity.Structured.Natural

/-!
# Uniform machines for closed-shape counts

The flag count is twice the input edge count. The vertex count is the
length of the already certified arity table, so it includes isolated
nullary rows. Both programs work under the dependent raw-code encoding
with a single TM2 witness across all input sizes.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge.ClosedCountsUniform

open Undec.Core.Holant
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open ClosedPortTableUniform

noncomputable def flatFlagCountProgram :
    Program (ℕ × (List FlatRow × List FlatRow)) ℕ
      flatCodeEncoding natBitEncoding :=
  TM2NatShift.doubleProgram.comp
    (projectFirst natBitEncoding flatSidesEncoding)

theorem flatFlagCountProgram_run (code : RawCode) :
    flatFlagCountProgram.run (flattenCode code) =
      (closedRawShape code).flagCount := by
  change 2 * code.edgeCount = code.edgeCount * 2
  omega

/-- Count the two flags of each input edge. -/
noncomputable def flagCountProgram :
    Program RawCode ℕ rawCodeBitEncoding natBitEncoding where
  run := fun code => (closedRawShape code).flagCount
  outputSize :=
    PolynomialOutputSize.transport_encoding
      (inputMap := flattenCode)
      (function := fun code : RawCode => (closedRawShape code).flagCount)
      flattenCode_encode_eq
      (fun code => by rw [flatFlagCountProgram_run code])
      flatFlagCountProgram.outputSize
  polytime :=
    PolytimeComputable.transport_encoding
      (inputMap := flattenCode)
      (function := fun code : RawCode => (closedRawShape code).flagCount)
      flattenCode_encode_eq
      (fun code => by rw [flatFlagCountProgram_run code])
      flatFlagCountProgram.polytime

/-- Counting the certified arity list counts all input vertices, including
rows with no incident edges. -/
noncomputable def vertexCountProgram :
    Program RawCode ℕ rawCodeBitEncoding natBitEncoding :=
  ((lengthFramedList natBitEncoding).comp
    ClosedArityUniform.program).transport
      (fun code => (closedRawShape code).vertexCount)
      (fun code => by
        change ((closedRawShape code).arity).length =
          (closedRawShape code).vertexCount
        simp [closedRawShape])

theorem closedRawShape_flagCount_polytime :
    PolytimeComputable rawCodeBitEncoding natBitEncoding
      (fun code : RawCode => (closedRawShape code).flagCount) :=
  flagCountProgram.polytime

theorem closedRawShape_vertexCount_polytime :
    PolytimeComputable rawCodeBitEncoding natBitEncoding
      (fun code : RawCode => (closedRawShape code).vertexCount) :=
  vertexCountProgram.polytime

end Undec.Core.Holant.Bridge.ClosedCountsUniform
