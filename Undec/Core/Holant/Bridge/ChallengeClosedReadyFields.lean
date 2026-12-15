module

public import Undec.Core.Holant.Bridge.ChallengeClosedCountsUniform
public import Undec.Core.Holant.Bridge.ChallengeClosedLabelsUniform

/-!
# One program for the completed closed-constructor fields

The count, arity, port-flag, and vertex-label machines share the same
`RawCode` input encoding. Product fanout packages them into one uniform
polynomial-time TM2 endpoint. Attachment and pairing tables are the two
remaining nonconstant shape fields.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge.ClosedReadyFields

open Undec.Core.Holant
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

abbrev Fields :=
  (ℕ × ℕ) ×
    (List ℕ × (List (List ℕ) × List (Bool × ℕ)))

def encoding : BitEncoding Fields :=
  prodBitEncoding
    (prodBitEncoding natBitEncoding natBitEncoding)
    (prodBitEncoding
      (listBitEncoding natBitEncoding)
      (prodBitEncoding
        (listBitEncoding (listBitEncoding natBitEncoding))
        (listBitEncoding ClosedLabelsUniform.labelEncoding)))

def fields (code : RawCode) : Fields :=
  (((closedRawShape code).flagCount,
      (closedRawShape code).vertexCount),
    ((closedRawShape code).arity,
      ((closedRawShape code).portFlag,
        closedRawLabelRows code)))

/-- Assemble a boundary-free raw shape once attachment and pairing tables
are supplied. Vertex labels remain in the ready fields for the complete
labelled output word. -/
def assembleShape (ready : Fields)
    (attach pairing : List ℕ) : Diagram.RawShapeCode where
  flagCount := ready.1.1
  vertexCount := ready.1.2
  boundaryCount := 0
  attach := attach
  pairing := pairing
  arity := ready.2.1
  portFlag := ready.2.2.1
  boundaryFlag := []
  circles := 0

/-- The remaining data needed to build the exact closed raw shape are its
attachment and pairing lists. -/
theorem assembleShape_fields (code : RawCode) :
    assembleShape (fields code)
      (closedRawShape code).attach
      (closedRawShape code).pairing =
        closedRawShape code := by
  rfl

/-- A single proof-carrying program computes every currently completed
field, uniformly over the input edge count and row lengths. -/
noncomputable def program :
    Program RawCode Fields rawCodeBitEncoding encoding :=
  ((ClosedCountsUniform.flagCountProgram.fanout
      ClosedCountsUniform.vertexCountProgram).fanout
    (ClosedArityUniform.program.fanout
      (ClosedPortTableUniform.program.fanout
        ClosedLabelsUniform.program))).transport
      fields (fun _ => rfl)

theorem fields_polytime :
    PolytimeComputable rawCodeBitEncoding encoding fields :=
  program.polytime

theorem fields_polynomialOutputSize :
    PolynomialOutputSize rawCodeBitEncoding encoding fields :=
  program.outputSize

end Undec.Core.Holant.Bridge.ClosedReadyFields
