module

public import Undec.Core.Holant.Problem.CountingVerifierCanonicalStepBitStreams
public import Undec.Core.Holant.Problem.CountingVerifierCanonicalExplicitRowInputs
public import Undec.Core.Holant.Problem.CountingTableauPostfixWireMaps
public import Undec.Core.Holant.Complexity.Structured.UnaryConversion

/-!
# Physical second-row input streams for a local transition

The second row starts immediately after the first canonical row.
The verifier's source-paid unary bit dimension is converted to binary
and used to shift every explicit canonical row-input token. The
result is the exact typed second-row input literal for each bit.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.VerifierCanonicalNextRowShift

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Problem.TM2CanonicalBitIndex
open Undec.Core.Holant.Problem.VerifierCanonicalInitialBitStreams
open Undec.Core.Holant.Problem.VerifierCanonicalExplicitRowInputs
open Undec.Core.Holant.Problem.TableauPostfixWireMaps

local notation "N" => natBitEncoding
local notation "T" => prodBitEncoding N N
local notation "L" => listBitEncoding T
local notation "R" => listBitEncoding L
local notation "B" => bitstringEncoding

/-- Exact binary row dimension, computed from the public source word
through its unary-payable polynomial. -/
noncomputable def rowDimensionBinary
    (problem : CountingProblem) :
    Program (List Bool) ℕ B N :=
  unaryToBinary.comp
    (VerifierDimensionsProgram.rowBits problem)

@[simp] theorem rowDimensionBinary_run
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (rowDimensionBinary problem).run source =
      palette.dimension
        (problem.verifierStackPolynomial.eval source.length) := by
  rw [rowDimensionBinary, Program.comp_run,
    unaryToBinary_run,
    VerifierDimensionsProgram.rowBits_run]
  exact (palette.dimension_eq_card _).symm

/-- Physical shift of every explicit row-input stream into the
second half of a local pair of rows. -/
noncomputable def program
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    Program (List Bool) (List (List (ℕ × ℕ))) B R :=
  (retainedWordRow shiftStream).comp
    ((rowDimensionBinary problem).fanout
      (VerifierCanonicalExplicitRowInputs.program
        problem palette))

@[simp] theorem program_run
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (program problem palette).run source =
      ((VerifierCanonicalExplicitRowInputs.program
        problem palette).run source).map
          (fun stream =>
            stream.map
              (Undec.Core.Holant.Problem.BooleanExpression.PostfixReindex.mapInputToken
                (fun wire =>
                  palette.dimension
                    (problem.verifierStackPolynomial.eval source.length) +
                    wire))) := by
  simp [program,
    rowDimensionBinary_run problem palette]

/-- Exact second-row input token at every canonical row coordinate. -/
theorem program_bitList
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (program problem palette).run source =
      (bitList problem.verifierMachine.tm palette
        (problem.verifierStackPolynomial.eval source.length)).map
        (fun bit =>
          [(2, palette.dimension
            (problem.verifierStackPolynomial.eval source.length) +
            (palette.wire
              (problem.verifierStackPolynomial.eval source.length)
              bit).val)]) := by
  rw [program_run,
    VerifierCanonicalExplicitRowInputs.program_bitList]
  simp [List.map_map,
    Undec.Core.Holant.Problem.BooleanExpression.PostfixReindex.mapInputToken]

end Undec.Core.Holant.Problem.VerifierCanonicalNextRowShift
