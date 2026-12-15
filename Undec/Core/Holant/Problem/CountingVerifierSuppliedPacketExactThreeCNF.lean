module

public import Undec.Core.Holant.Problem.CountingVerifierPublicInputCount
public import Undec.Core.Holant.Problem.CountingPostfixExactThreeCNFProgram

/-!
# Source-to-exact-three-CNF from a supplied physical tableau packet

The public source word pays for the exact tableau circuit input arity.
A separately supplied polynomial-time program prints the three
canonical local-formula stream families.  This module composes them
with the checked packet-to-CNF machine and states its exact output
equation.  Constructing the packet program remains a separate task.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.VerifierSuppliedPacketExactThreeCNF

open scoped Classical
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "T" => prodBitEncoding N N
local notation "L" => listBitEncoding T
local notation "R" => listBitEncoding L
local notation "PacketBits" => prodBitEncoding (prodBitEncoding L R) L
private noncomputable abbrev U := ThreeCNF.bitizedUnaryCountEncoding
private noncomputable abbrev InputBits := prodBitEncoding U PacketBits

/-- Complete standard-TM2 composition from the literal source bit
word and a supplied physical stream-packet writer to the official
exact-width three-CNF word. -/
noncomputable def word
    (problem : CountingProblem)
    (packet : Program (List Bool)
      WholeTableauPostfixAssembler.Packet
      bitstringEncoding PacketBits) :
    Program (List Bool) (List Alphabet)
      bitstringEncoding alphabetWordBitEncoding :=
  PostfixExactThreeCNFProgram.word.comp
    ((VerifierDimensionsProgram.publicWholeInputCount problem).fanout
      packet)

@[simp] theorem word_run
    (problem : CountingProblem)
    (packet : Program (List Bool)
      WholeTableauPostfixAssembler.Packet
      bitstringEncoding PacketBits)
    (source : List Bool) :
    (word problem packet).run source =
      PostfixExactThreeCNFProgram.word.run
        (problem.verifierWholeInputPolynomial.eval source.length,
          packet.run source) := by
  simp [word]

/-- Correct local streams yield the exact public CNF word of the
specified typed Boolean expression.  The arity equality is explicit
so a canonical-row printer may establish it through its own
dimension theorem. -/
theorem word_of_expression
    (problem : CountingProblem)
    (packet : Program (List Bool)
      WholeTableauPostfixAssembler.Packet
      bitstringEncoding PacketBits)
    (source : List Bool) {inputs : ℕ}
    (expr : BooleanExpression inputs)
    (harity : problem.verifierWholeInputPolynomial.eval
      source.length = inputs)
    (hpacket : WholeTableauPostfixAssembler.program.run
      (packet.run source) = expr.postfixTokens) :
    (word problem packet).run source =
      (BooleanExpression.closedCircuit expr).2.toThreeCNF.exactify.encode := by
  rw [word_run, harity]
  exact PostfixExactThreeCNFProgram.word_of_expression
    expr (packet.run source) hpacket

/-- The complete public output is deliverable as literal statement
alphabet symbols in polynomial time, relative only to the supplied
physical stream-packet program. -/
theorem word_public_polytime
    (problem : CountingProblem)
    (packet : Program (List Bool)
      WholeTableauPostfixAssembler.Packet
      bitstringEncoding PacketBits) :
    Nonempty (Turing.TM2ComputableInPolyTime
      bitstringEncoding.encode
      (id : List Alphabet → List Alphabet)
      (word problem packet).run) := by
  obtain ⟨constant, exponent, hbound⟩ :=
    (word problem packet).outputSize
  let bound : Polynomial ℕ :=
    Polynomial.C constant * (Polynomial.X + 1) ^ exponent
  have houtput (source : List Bool) :
      (alphabetWordBitEncoding.encode
        ((word problem packet).run source)).length ≤
      bound.eval (bitstringEncoding.encode source).length := by
    simpa [bound, BitEncoding.size,
      Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_pow] using hbound source
  have hwitness := tm2Polytime_comp_of_output_length
    (word problem packet).polytime
    ⟨AlphabetDecodeMachine.unbitizeAnyWitness id⟩
    bound houtput
  simpa [Function.comp_def] using hwitness

end Undec.Core.Holant.Problem.VerifierSuppliedPacketExactThreeCNF
