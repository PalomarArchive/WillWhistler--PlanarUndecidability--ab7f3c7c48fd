module

public import Undec.Core.Holant.Problem.CountingVerifierCanonicalWholeFormulaSemantics
public import Undec.Core.Holant.Problem.CountingTableauPostfixWireMaps
public import Undec.Core.Holant.Complexity.Structured.NaturalMultiplication
public import Undec.Core.Holant.Complexity.Structured.UnaryConversion

/-!
# Physical global offsets for direct canonical local streams

The direct local printers use witness-plus-row or pair-of-row wire
indices. The whole-tableau postfix assembler needs flat row-major
indices. This file computes the three numeric offsets from the public
source and a binary time index, then applies the checked physical
postfix stream shifter. The local transition printer remains a
supplied standard-TM2 program.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.VerifierCanonicalGlobalStreamPrograms

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem.TM2CanonicalBitIndex
open Undec.Core.Holant.Complexity.Structured

local notation "B" => bitstringEncoding
local notation "N" => natBitEncoding
local notation "T" => prodBitEncoding N N
local notation "L" => listBitEncoding T
local notation "I" => prodBitEncoding B N

/-- The source-paid final-row flat offset, computed in binary. -/
noncomputable def finalOffset (problem : CountingProblem) :
    Program (List Bool) ℕ B N :=
  unaryToBinary.comp
    (VerifierDimensionsProgram.sourcePolynomial
      (problem.witnessLength +
        problem.verifierTimePolynomial *
          problem.verifierBitPolynomial))

@[simp] theorem finalOffset_run
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (finalOffset problem).run source =
      problem.witnessLength.eval source.length +
        problem.verifierTimePolynomial.eval source.length *
          palette.dimension
            (problem.verifierStackPolynomial.eval source.length) := by
  have hrow := (palette.dimension_eq_card
    (problem.verifierStackPolynomial.eval source.length)).trans
      (problem.verifierBitIndex_card source)
  simp only [finalOffset, Program.comp_run, unaryToBinary_run,
    VerifierDimensionsProgram.sourcePolynomial_run]
  rw [hrow]
  simp [CountingProblem.verifierBitPolynomial]

/-- Source plus one binary step computes the flat offset of that
step's first row. No time-dependent table of wire indices is used. -/
noncomputable def transitionOffset (problem : CountingProblem) :
    Program (List Bool × ℕ) ℕ I N := by
  let source : Program (List Bool × ℕ) (List Bool) I B :=
    projectFirst B N
  let step : Program (List Bool × ℕ) ℕ I N :=
    projectSecond B N
  let witness := (unaryToBinary.comp
    (VerifierDimensionsProgram.sourcePolynomial
      problem.witnessLength)).comp source
  let row := (unaryToBinary.comp
    (VerifierDimensionsProgram.sourcePolynomial
      problem.verifierBitPolynomial)).comp source
  exact add.comp (witness.fanout
    (multiplication.comp (step.fanout row)))

@[simp] theorem transitionOffset_run
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) (step : ℕ) :
    (transitionOffset problem).run (source, step) =
      problem.witnessLength.eval source.length +
        step * palette.dimension
          (problem.verifierStackPolynomial.eval source.length) := by
  have hrow := (palette.dimension_eq_card
    (problem.verifierStackPolynomial.eval source.length)).trans
      (problem.verifierBitIndex_card source)
  simp only [transitionOffset, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, unaryToBinary_run,
    VerifierDimensionsProgram.sourcePolynomial_run,
    multiplication_run, add_run]
  rw [hrow]

/-- The initial local formula already uses the first contiguous
segment of whole-tableau wires; the physical zero shift records the
embedding without computing a chosen wire permutation. -/
noncomputable def initial
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    Program (List Bool) (List (ℕ × ℕ)) B L :=
  TableauPostfixWireMaps.shiftStream.comp
    ((constant B N 0).fanout
      (VerifierCanonicalInitialRelationPostfix.program problem palette))

theorem initial_formula
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (initial problem palette).run source =
      (VerifierCanonicalWholeFormulaSemantics.initialTerm
        problem palette source).postfixTokens := by
  simp only [initial, Program.comp_run, Program.fanout_run,
    constant_run,
    VerifierCanonicalInitialRelationPostfix.program_formula]
  exact TableauPostfixWireMaps.initial_stream
    (problem.witnessLength.eval source.length)
    (problem.verifierTimePolynomial.eval source.length)
    (palette.dimension
      (problem.verifierStackPolynomial.eval source.length))
    (VerifierCanonicalInitialRelationPostfix.formula
      problem palette source)

/-- Compute the final-row offset and shift every physical input
token in the direct fixed-halt formula. -/
noncomputable def final
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    Program (List Bool) (List (ℕ × ℕ)) B L :=
  TableauPostfixWireMaps.shiftStream.comp
    ((finalOffset problem).fanout
      (VerifierCanonicalFinalRelationPostfix.program problem palette))

theorem final_formula
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (final problem palette).run source =
      (VerifierCanonicalWholeFormulaSemantics.finalTerm
        problem palette source).postfixTokens := by
  simp only [final, Program.comp_run, Program.fanout_run,
    finalOffset_run problem palette source,
    VerifierCanonicalFinalRelationPostfix.program_formula]
  exact TableauPostfixWireMaps.final_stream
    (problem.witnessLength.eval source.length)
    (problem.verifierTimePolynomial.eval source.length)
    (palette.dimension
      (problem.verifierStackPolynomial.eval source.length))
    (VerifierCanonicalFinalRelationPostfix.formula
      problem palette source)

/-- Shift a supplied physical local transition stream from its
two-row wire space into the source-wide flat wire space. -/
noncomputable def transition
    (problem : CountingProblem)
    (_palette : Palette problem.verifierMachine.tm)
    (localProgram : Program (List Bool × ℕ) (List (ℕ × ℕ)) I L) :
    Program (List Bool × ℕ) (List (ℕ × ℕ)) I L :=
  TableauPostfixWireMaps.shiftStream.comp
    ((transitionOffset problem).fanout localProgram)

theorem transition_formula
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (localProgram : Program (List Bool × ℕ) (List (ℕ × ℕ)) I L)
    (source : List Bool)
    (step : Fin (problem.verifierTimePolynomial.eval source.length))
    (hlocal : localProgram.run (source, step.val) =
      (VerifierCanonicalTransitionSemantics.formula
        problem.verifierMachine.tm palette
        (problem.verifierStackPolynomial.eval source.length)).postfixTokens) :
    (transition problem palette localProgram).run (source, step.val) =
      (VerifierCanonicalWholeFormulaSemantics.transitionAt
        problem palette source step.val).postfixTokens := by
  simp only [transition, Program.comp_run, Program.fanout_run,
    transitionOffset_run problem palette source step.val, hlocal]
  rw [VerifierCanonicalWholeFormulaSemantics.transitionAt,
    dite_eq_left step.isLt]
  exact TableauPostfixWireMaps.transition_stream
    (problem.witnessLength.eval source.length)
    (problem.verifierTimePolynomial.eval source.length)
    (palette.dimension
      (problem.verifierStackPolynomial.eval source.length))
    step
    (VerifierCanonicalTransitionSemantics.formula
      problem.verifierMachine.tm palette
      (problem.verifierStackPolynomial.eval source.length))

/-- The source-wide physical packet with checked initial and final
printers and one supplied local two-row transition printer. -/
noncomputable def packet
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (localProgram : Program (List Bool × ℕ) (List (ℕ × ℕ)) I L) :
    Program (List Bool) WholeTableauPostfixAssembler.Packet
      B (prodBitEncoding
        (prodBitEncoding L (listBitEncoding L)) L) :=
  VerifierCanonicalSourcePacketHost.packet problem
    (initial problem palette) (final problem palette)
    (transition problem palette localProgram)

/-- A correct local transition stream is the only remaining semantic
printer premise for the source-paid exact-three-CNF reduction. The
whole-formula comparison holds on every raw Boolean assignment. -/
theorem packet_word_and_count
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (localProgram : Program (List Bool × ℕ) (List (ℕ × ℕ)) I L)
    (source : List Bool)
    (hlocal : ∀ step <
      problem.verifierTimePolynomial.eval source.length,
      localProgram.run (source, step) =
        (VerifierCanonicalTransitionSemantics.formula
          problem.verifierMachine.tm palette
          (problem.verifierStackPolynomial.eval source.length)).postfixTokens) :
    (VerifierSuppliedPacketExactThreeCNF.word problem
      (packet problem palette localProgram)).run source =
        (BooleanExpression.closedCircuit
          (VerifierCanonicalWholeFormulaSemantics.formula
            problem palette source)).2.toThreeCNF.exactify.encode ∧
      problem.count source =
        (BooleanExpression.closedCircuit
          (VerifierCanonicalWholeFormulaSemantics.formula
            problem palette source)).2.toThreeCNF.exactify.count := by
  let transitionProgram := transition problem palette localProgram
  have htransition : ∀ step <
      problem.verifierTimePolynomial.eval source.length,
      transitionProgram.run (source, step) =
        (VerifierCanonicalWholeFormulaSemantics.transitionAt
          problem palette source step).postfixTokens := by
    intro step hstep
    exact transition_formula problem palette localProgram source
      ⟨step, hstep⟩ (hlocal step hstep)
  change (VerifierSuppliedPacketExactThreeCNF.word problem
      (VerifierCanonicalSourcePacketHost.packet problem
        (initial problem palette) (final problem palette)
        transitionProgram)).run source = _ ∧ _
  exact VerifierCanonicalSourcePacketHost.sourcePacket_word_and_count
    problem palette (initial problem palette) (final problem palette)
    transitionProgram source
    (VerifierCanonicalWholeFormulaSemantics.initialTerm
      problem palette source)
    (VerifierCanonicalWholeFormulaSemantics.finalTerm
      problem palette source)
    (VerifierCanonicalWholeFormulaSemantics.transitionAt
      problem palette source)
    (initial_formula problem palette source)
    (final_formula problem palette source)
    htransition
    (VerifierCanonicalWholeFormulaSemantics.formula_eval_eq_verifierCircuit
      problem palette source)

end Undec.Core.Holant.Problem.VerifierCanonicalGlobalStreamPrograms
