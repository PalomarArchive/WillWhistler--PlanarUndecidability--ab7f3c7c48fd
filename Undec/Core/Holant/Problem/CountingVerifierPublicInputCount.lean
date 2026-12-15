module

public import Undec.Core.Holant.Problem.CountingVerifierDimensionsProgram
public import Undec.Core.Holant.Problem.CountingUnaryCountTranscoder

/-!
# Public-unary tableau circuit input count

The verifier's whole-tableau input dimension is already computed from
the literal source word in structured unary. The checked finite
transcoder changes only its encoding to the public unary word used by
the official circuit serializer.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.VerifierDimensionsProgram

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.Structured

/-- The public-unary external input width for the verifier circuit. -/
noncomputable def publicWholeInputCount
    (problem : CountingProblem) :
    Program (List Bool) ℕ bitstringEncoding
      ThreeCNF.bitizedUnaryCountEncoding :=
  PublicUnaryCount.FramedToPublic.toPublic.comp
    (wholeInputCount problem)

@[simp] theorem publicWholeInputCount_run
    (problem : CountingProblem) (source : List Bool) :
    (publicWholeInputCount problem).run source =
      problem.verifierWholeInputPolynomial.eval source.length := by
  simp [publicWholeInputCount]

end Undec.Core.Holant.Problem.VerifierDimensionsProgram
