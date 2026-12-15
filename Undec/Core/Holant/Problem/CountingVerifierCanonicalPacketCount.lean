module

public import Undec.Core.Holant.Problem.CountingVerifierCanonicalExpressionParsimony
public import Undec.Core.Holant.Problem.CountingVerifierSuppliedPacketExactThreeCNF

/-!
# Source packets for canonical counting verifier expressions

The canonical row-major tableau has the same number of external
Boolean inputs as the public verifier circuit. Consequently a
physically printed packet for a semantically correct canonical
expression has both the exact official three-CNF output word and
the original #P count. Constructing that packet printer from the
source remains a separate local-formula task.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.TM2CanonicalBitIndex
open Undec.Core.Holant.Complexity.Structured

/-- The explicit canonical row-major tableau arity is exactly the
source-paid public circuit input count. -/
theorem CountingProblem.canonicalWholeInput_card
    (problem : CountingProblem)
    (palette : Undec.Core.Holant.Problem.TM2CanonicalBitIndex.Palette
      problem.verifierMachine.tm)
    (source : List Bool) :
    problem.witnessLength.eval source.length +
      (problem.verifierTimePolynomial.eval source.length + 1) *
        palette.dimension
          (problem.verifierStackPolynomial.eval source.length) =
      problem.verifierWholeInputPolynomial.eval source.length := by
  rw [palette.dimension_eq_card]
  exact problem.verifierWholeInput_card source

local notation "N" => natBitEncoding
local notation "T" => prodBitEncoding N N
local notation "L" => listBitEncoding T
local notation "R" => listBitEncoding L
local notation "PacketBits" => prodBitEncoding (prodBitEncoding L R) L

/-- A supplied physical canonical stream packet prints exactly the
parsimonious official CNF word; under pointwise semantic agreement,
that CNF has the original public counting problem's count. -/
theorem CountingProblem.canonicalPacket_word_and_count
    (problem : CountingProblem)
    (palette : Undec.Core.Holant.Problem.TM2CanonicalBitIndex.Palette
      problem.verifierMachine.tm)
    (packet : Program (List Bool)
      WholeTableauPostfixAssembler.Packet
      bitstringEncoding PacketBits)
    (source : List Bool)
    (expr : BooleanExpression
      (problem.witnessLength.eval source.length +
        (problem.verifierTimePolynomial.eval source.length + 1) *
          palette.dimension
            (problem.verifierStackPolynomial.eval source.length)))
    (hpacket : WholeTableauPostfixAssembler.program.run
      (packet.run source) = expr.postfixTokens)
    (hsem : ∀ assignment,
      expr.eval assignment =
        (problem.verifierWholeTableauCircuit source).2.eval
          ((palette.flatEquiv
            (problem.witnessLength.eval source.length)
            (problem.verifierTimePolynomial.eval source.length)
            (problem.verifierStackPolynomial.eval source.length)).symm
              assignment)) :
    (VerifierSuppliedPacketExactThreeCNF.word problem packet).run
        source =
      (BooleanExpression.closedCircuit expr).2.toThreeCNF.exactify.encode ∧
    problem.count source =
      (BooleanExpression.closedCircuit expr).2.toThreeCNF.exactify.count := by
  constructor
  · exact VerifierSuppliedPacketExactThreeCNF.word_of_expression
      problem packet source expr
      (problem.canonicalWholeInput_card palette source).symm
      hpacket
  · exact problem.count_eq_canonicalExpressionExactThreeCNF
      palette source expr hsem

end Undec.Core.Holant.Statement
