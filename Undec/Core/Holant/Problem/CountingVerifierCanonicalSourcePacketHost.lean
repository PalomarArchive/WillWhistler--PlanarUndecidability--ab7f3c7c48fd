module

public import Undec.Core.Holant.Problem.CountingVerifierDimensionsProgram
public import Undec.Core.Holant.Problem.CountingWholeTableauPostfixAssembler
public import Undec.Core.Holant.Complexity.Structured.RetainedWordRow
public import Undec.Core.Holant.Complexity.Structured.UnaryRange

/-!
# Source-wide host for a canonical verifier stream packet

The source-paid time bound is enumerated in unary, then a supplied
physical local transition printer runs at each binary time index
while retaining the public source word. Supplied initial and final
printers complete the three-part packet consumed by the existing
postfix and exact-three-CNF compilers. This file isolates the generic
cost and ordering argument from the particular TM2 statement-body
printer, which remains to be supplied.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.VerifierCanonicalSourcePacketHost

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.Structured

local notation "B" => bitstringEncoding
local notation "N" => natBitEncoding
local notation "T" => prodBitEncoding N N
local notation "L" => listBitEncoding T
local notation "R" => listBitEncoding L
local notation "PacketBits" => prodBitEncoding (prodBitEncoding L R) L

/-- The public source is retained while the complete source-paid
time range is mapped through a supplied transition stream program. -/
noncomputable def transitionRows
    (problem : CountingProblem)
    (transition : Program (List Bool × ℕ) (List (ℕ × ℕ))
      (prodBitEncoding B N) L) :
    Program (List Bool) (List (List (ℕ × ℕ))) B R :=
  (retainedWordRow transition).comp
    ((Program.identity B).fanout
      (unaryRange.comp
        (VerifierDimensionsProgram.sourcePolynomial
          problem.verifierTimePolynomial)))

@[simp] theorem transitionRows_run
    (problem : CountingProblem)
    (transition : Program (List Bool × ℕ) (List (ℕ × ℕ))
      (prodBitEncoding B N) L)
    (source : List Bool) :
    (transitionRows problem transition).run source =
      (List.range
        (problem.verifierTimePolynomial.eval source.length)).map
          (fun step => transition.run (source, step)) := by
  simp [transitionRows]

/-- Physically construct the exact nested packet shape expected by
the existing tableau postfix assembler. -/
noncomputable def packet
    (problem : CountingProblem)
    (initial final : Program (List Bool) (List (ℕ × ℕ)) B L)
    (transition : Program (List Bool × ℕ) (List (ℕ × ℕ))
      (prodBitEncoding B N) L) :
    Program (List Bool) WholeTableauPostfixAssembler.Packet
      B PacketBits :=
  (initial.fanout (transitionRows problem transition)).fanout final

@[simp] theorem packet_run
    (problem : CountingProblem)
    (initial final : Program (List Bool) (List (ℕ × ℕ)) B L)
    (transition : Program (List Bool × ℕ) (List (ℕ × ℕ))
      (prodBitEncoding B N) L)
    (source : List Bool) :
    (packet problem initial final transition).run source =
      ((initial.run source,
        (List.range
          (problem.verifierTimePolynomial.eval source.length)).map
            (fun step => transition.run (source, step))),
        final.run source) := by
  simp [packet]

/-- A local expression certificate for each of the three supplied
printers identifies the assembled source stream exactly with the
postfix form of their Boolean conjunction. -/
theorem packet_conjunction
    (problem : CountingProblem)
    (initial final : Program (List Bool) (List (ℕ × ℕ)) B L)
    (transition : Program (List Bool × ℕ) (List (ℕ × ℕ))
      (prodBitEncoding B N) L)
    (source : List Bool) {inputs : ℕ}
    (initialExpr finalExpr : BooleanExpression inputs)
    (transitionExpr : ℕ → BooleanExpression inputs)
    (hinitial : initial.run source = initialExpr.postfixTokens)
    (hfinal : final.run source = finalExpr.postfixTokens)
    (htransition : ∀ step <
      problem.verifierTimePolynomial.eval source.length,
        transition.run (source, step) =
          (transitionExpr step).postfixTokens) :
    WholeTableauPostfixAssembler.program.run
      ((packet problem initial final transition).run source) =
      (BooleanExpression.conj initialExpr
        (BooleanExpression.conj
          (BooleanExpression.bigAnd
            ((List.range
              (problem.verifierTimePolynomial.eval source.length)).map
                transitionExpr))
          finalExpr)).postfixTokens := by
  rw [packet_run, hinitial, hfinal]
  have hterms :
      (List.range
        (problem.verifierTimePolynomial.eval source.length)).map
          (fun step => transition.run (source, step)) =
        ((List.range
          (problem.verifierTimePolynomial.eval source.length)).map
            transitionExpr).map BooleanExpression.postfixTokens := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro step hstep
    exact htransition step (List.mem_range.mp hstep)
  rw [hterms]
  exact WholeTableauPostfixAssembler.program_conjunction
    initialExpr finalExpr _

end Undec.Core.Holant.Problem.VerifierCanonicalSourcePacketHost
