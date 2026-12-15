module

public import Undec.Core.Holant.Problem.CountingVerifierCanonicalExplicitRowInputs
public import Undec.Core.Holant.Problem.CountingTableauPostfixWireMaps
public import Undec.Core.Holant.Complexity.Structured.UnaryConversion

/-!
# Shift canonical row-input tokens past the witness prefix

The initial relation's external wires consist of witness bits followed
by one canonical row. The witness length is computed in unary from the
public source, converted to binary, then retained while every framed
row-input stream is shifted by that numeric offset.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.VerifierCanonicalInitialRowShift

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

/-- Physical binary witness width computed from the public source. -/
noncomputable def witnessLengthBinary
    (problem : CountingProblem) :
    Program (List Bool) ℕ B N :=
  unaryToBinary.comp
    (VerifierDimensionsProgram.sourcePolynomial
      problem.witnessLength)

@[simp] theorem witnessLengthBinary_run
    (problem : CountingProblem)
    (source : List Bool) :
    (witnessLengthBinary problem).run source =
      problem.witnessLength.eval source.length := by
  simp [witnessLengthBinary]

/-- Physical shift of every canonical row input stream by the
source-paid binary witness width. -/
noncomputable def program
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    Program (List Bool) (List (List (ℕ × ℕ))) B R :=
  (retainedWordRow shiftStream).comp
    ((witnessLengthBinary problem).fanout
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
                  problem.witnessLength.eval source.length + wire))) := by
  simp [program]

/-- Exact typed external input token for every initial-row bit,
including the witness prefix. -/
theorem program_bitList
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (program problem palette).run source =
      (bitList problem.verifierMachine.tm palette
        (problem.verifierStackPolynomial.eval source.length)).map
        (fun bit =>
          [(2, problem.witnessLength.eval source.length +
            (palette.wire
              (problem.verifierStackPolynomial.eval source.length)
              bit).val)]) := by
  rw [program_run,
    VerifierCanonicalExplicitRowInputs.program_bitList]
  simp [List.map_map,
    Undec.Core.Holant.Problem.BooleanExpression.PostfixReindex.mapInputToken]

end Undec.Core.Holant.Problem.VerifierCanonicalInitialRowShift
