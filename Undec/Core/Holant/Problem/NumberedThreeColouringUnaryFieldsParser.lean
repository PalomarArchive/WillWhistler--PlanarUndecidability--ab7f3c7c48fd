module

public import Undec.Core.Holant.Problem.NumberedThreeColouringPublicParser
public import Undec.Core.Holant.Problem.CountingUnaryCountTranscoder

/-!
# Keep the public numbered graph's unary vertex budget

The binary-field parser is useful for endpoint arithmetic, but a
quadratic grid must enumerate its vertex indices from the *physical*
unary source field. This variant preserves that budget as a framed
unary natural while parsing the endpoint list into canonical numeric
frames. All transformations are checked standard-TM2 programs.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringPublicParser

open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Statement

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "RawInput" =>
  bitizedEncoding fieldsWord fieldsWord_injective
local notation "UnaryFields" =>
  prodBitEncoding unaryNatBitEncoding NL

/-- Split the graph pair and retain its vertex count in a physical
framed unary representation. -/
noncomputable def rawUnaryFieldsProgram :
    Program (ℕ × List ℕ) (ℕ × List ℕ)
      RawInput UnaryFields :=
  (PublicUnaryCount.toFramed.parallel
    Potts.bitizedNaturalListToFramed).comp
      (OneInThreePublicPairParser.pairFields
        ThreeCNF.encodeUnaryCount (encodeList encodeNat)
        ThreeCNF.encodeUnaryCount_injective
        encodeNatList_injective
        (by intro width; simp [ThreeCNF.encodeUnaryCount]))

@[simp] theorem rawUnaryFieldsProgram_run
    (fields : ℕ × List ℕ) :
    rawUnaryFieldsProgram.run fields = fields := by
  rcases fields with ⟨width, endpoints⟩
  change (PublicUnaryCount.toFramed.run width,
    Potts.bitizedNaturalListToFramed.run endpoints) =
      (width, endpoints)
  simp [Potts.bitizedNaturalListToFramed, Program.ofPolytime]

/-- A source-paid parser on exactly the public numbered graph word.
The unary vertex count is still available for nested physical grid
enumeration. -/
noncomputable def graphUnaryFieldsProgram :
    Program NumberedThreeColouringGraph (ℕ × List ℕ)
      numberedThreeColouringBitEncoding UnaryFields := by
  have hinput (graph : NumberedThreeColouringGraph) :
      (RawInput).encode (rawFields graph) =
        numberedThreeColouringBitEncoding.encode graph := by
    rfl
  have houtput (graph : NumberedThreeColouringGraph) :
      (UnaryFields).encode
          (rawUnaryFieldsProgram.run (rawFields graph)) =
        (UnaryFields).encode (rawFields graph) := by
    rw [rawUnaryFieldsProgram_run]
  exact {
    run := rawFields
    outputSize := PolynomialOutputSize.transport_encoding
      rawFields rawFields hinput houtput rawUnaryFieldsProgram.outputSize
    polytime := PolytimeComputable.transport_encoding
      rawFields rawFields hinput houtput rawUnaryFieldsProgram.polytime }

@[simp] theorem graphUnaryFieldsProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphUnaryFieldsProgram.run graph =
      (graph.vertexCount, graph.numericEndpoints) := rfl

end Undec.Core.Holant.Problem.NumberedThreeColouringPublicParser
