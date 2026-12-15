module

public import Undec.Core.Holant.Problem.CountingVerifierCanonicalSourcePacketHost
public import Undec.Core.Holant.Problem.CountingVerifierCanonicalPacketCount

/-!
# Public counting value of a locally certified source packet

The physical source-wide packet host combines independently checked
initial, transition, and final token printers. If their expressions
agree pointwise with the canonical verifier tableau, the already
proved parsimonious exact-three-CNF compiler gives both the exact
official word and the original public #P count. The local printers
and semantic comparison are explicit inputs to this theorem.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.VerifierCanonicalSourcePacketHost

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem.TM2CanonicalBitIndex
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Complexity.Structured

local notation "B" => bitstringEncoding
local notation "N" => natBitEncoding
local notation "T" => prodBitEncoding N N
local notation "L" => listBitEncoding T

/-- Number of explicitly printed canonical tableau inputs. -/
noncomputable abbrev inputCount
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) : ℕ :=
  problem.witnessLength.eval source.length +
    (problem.verifierTimePolynomial.eval source.length + 1) *
      palette.dimension
        (problem.verifierStackPolynomial.eval source.length)

/-- The Boolean expression assembled from the local source streams
in the exact row-major time order of the physical packet host. -/
noncomputable def assembledExpression
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool)
    (initialExpr finalExpr : BooleanExpression
      (inputCount problem palette source))
    (transitionExpr : ℕ → BooleanExpression
      (inputCount problem palette source)) :
    BooleanExpression (inputCount problem palette source) :=
  BooleanExpression.conj initialExpr
    (BooleanExpression.conj
      (BooleanExpression.bigAnd
        ((List.range
          (problem.verifierTimePolynomial.eval source.length)).map
            transitionExpr))
      finalExpr)

/-- A source-paid local printer suite whose assembled expression is
the canonical verifier predicate prints a parsimonious official
exact-three-CNF word with exactly the public counting value. -/
theorem sourcePacket_word_and_count
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (initial final : Program (List Bool) (List (ℕ × ℕ)) B L)
    (transition : Program (List Bool × ℕ) (List (ℕ × ℕ))
      (prodBitEncoding B N) L)
    (source : List Bool)
    (initialExpr finalExpr : BooleanExpression
      (inputCount problem palette source))
    (transitionExpr : ℕ → BooleanExpression
      (inputCount problem palette source))
    (hinitial : initial.run source = initialExpr.postfixTokens)
    (hfinal : final.run source = finalExpr.postfixTokens)
    (htransition : ∀ step <
      problem.verifierTimePolynomial.eval source.length,
        transition.run (source, step) =
          (transitionExpr step).postfixTokens)
    (hsem : ∀ assignment,
      (assembledExpression problem palette source
        initialExpr finalExpr transitionExpr).eval assignment =
        (problem.verifierWholeTableauCircuit source).2.eval
          ((palette.flatEquiv
            (problem.witnessLength.eval source.length)
            (problem.verifierTimePolynomial.eval source.length)
            (problem.verifierStackPolynomial.eval source.length)).symm
              assignment)) :
    (VerifierSuppliedPacketExactThreeCNF.word problem
      (packet problem initial final transition)).run source =
        (BooleanExpression.closedCircuit
          (assembledExpression problem palette source
            initialExpr finalExpr transitionExpr)).2.toThreeCNF.exactify.encode ∧
      problem.count source =
        (BooleanExpression.closedCircuit
          (assembledExpression problem palette source
            initialExpr finalExpr transitionExpr)).2.toThreeCNF.exactify.count := by
  apply problem.canonicalPacket_word_and_count palette
    (packet problem initial final transition) source
    (assembledExpression problem palette source
      initialExpr finalExpr transitionExpr)
  · exact packet_conjunction problem initial final transition
      source initialExpr finalExpr transitionExpr
      hinitial hfinal htransition
  · exact hsem

end Undec.Core.Holant.Problem.VerifierCanonicalSourcePacketHost
