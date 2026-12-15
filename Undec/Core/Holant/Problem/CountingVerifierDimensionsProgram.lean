module

public import Undec.Core.Holant.Problem.CountingVerifierWholeTableauCircuit
public import Undec.Core.Holant.Complexity.Structured.FixedNaturalPolynomialEval

/-!
# Physical dimensions for the verifier tableau compiler

The verifier and its resource polynomials are fixed with the counting
problem. This standard-TM2 program reads the literal public source
bit word and computes the exact witness length, time bound, and stack
width in unary. A separate program prints the row-bit and whole-circuit
input arities in unary.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.VerifierDimensionsProgram

open scoped Classical
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.Structured

local notation "U" => unaryNatBitEncoding
local notation "B" => bitstringEncoding

/-- A fixed natural polynomial evaluated at the actual physical length
of the public source word. -/
noncomputable def sourcePolynomial
    (p : Polynomial ℕ) :
    Program (List Bool) ℕ B U :=
  (fixedNaturalPolynomialEval p).comp
    (physicalEncodingSizeUnary B)

@[simp] theorem sourcePolynomial_run
    (p : Polynomial ℕ) (source : List Bool) :
    (sourcePolynomial p).run source =
      p.eval source.length := by
  simp [sourcePolynomial, BitEncoding.size]

/-- Exact unary witness, time, and stack dimensions used by the
semantic verifier tableau. -/
noncomputable def dimensions
    (problem : CountingProblem) :
    Program (List Bool) ((ℕ × ℕ) × ℕ)
      B (prodBitEncoding (prodBitEncoding U U) U) :=
  ((sourcePolynomial problem.witnessLength).fanout
    (sourcePolynomial problem.verifierTimePolynomial)).fanout
      (sourcePolynomial problem.verifierStackPolynomial)

@[simp] theorem dimensions_run
    (problem : CountingProblem) (source : List Bool) :
    (dimensions problem).run source =
      ((problem.witnessLength.eval source.length,
        problem.verifierTimePolynomial.eval source.length),
        problem.verifierStackPolynomial.eval source.length) := by
  simp [dimensions]

/-- Exact row-bit dimension, including one-hot finite control and
stack-symbol coordinates. -/
noncomputable def rowBits
    (problem : CountingProblem) :
    Program (List Bool) ℕ B U :=
  sourcePolynomial problem.verifierBitPolynomial

@[simp] theorem rowBits_run
    (problem : CountingProblem) (source : List Bool) :
    (rowBits problem).run source =
      Undec.Core.Holant.Problem.TM2TransitionRelationCircuit.rowBits
        problem.verifierMachine.tm
        (problem.verifierStackPolynomial.eval source.length) := by
  rw [rowBits, sourcePolynomial_run]
  exact (problem.verifierBitIndex_card source).symm

/-- Exact number of external input bits of the tableau circuit. -/
noncomputable def wholeInputCount
    (problem : CountingProblem) :
    Program (List Bool) ℕ B U :=
  sourcePolynomial problem.verifierWholeInputPolynomial

@[simp] theorem wholeInputCount_run
    (problem : CountingProblem) (source : List Bool) :
    (wholeInputCount problem).run source =
      problem.verifierWholeInputPolynomial.eval
        source.length := by
  simp [wholeInputCount]

end Undec.Core.Holant.Problem.VerifierDimensionsProgram
