module

public import Undec.Core.Holant.Problem.CountingVerifierCanonicalStepStatementPrinter
public import Undec.Core.Holant.Problem.CountingVerifierCanonicalLabelCascadePostfix

/-!
# Physical fixed-label cascade at one source-and-slot output bit

The recursive statement compiler supplies one stream for each fixed
machine label. A source-and-slot conditional cascade tests the public
canonical one-hot label wires and selects the relevant statement
output. The theorem accepts exact branch and fallback streams at the
given physical context and prints precisely the old total-step bit
formula after canonical input-wire reindexing.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.VerifierCanonicalStepCascadePostfix

open scoped Classical
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2CanonicalBitIndex
open Undec.Core.Holant.Problem.TM2SymbolicMachineStep
open Undec.Core.Holant.Problem.TM2BoundaryStepCircuit
open Undec.Core.Holant.Problem.BooleanExpression

local notation "N" => natBitEncoding
local notation "T" => prodBitEncoding N N
local notation "L" => listBitEncoding T
local notation "B" => bitstringEncoding
local notation "I" => prodBitEncoding B N

/-- Fixed canonical one-hot test for one machine label, lifted to
source-and-slot input. -/
noncomputable def labelProgram
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (label : problem.verifierMachine.tm.Λ) :
    Program (List Bool × ℕ) (List (ℕ × ℕ)) I L :=
  constant I L [(2, (palette.label (some label)).val)]

theorem labelProgram_tokens
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (label : problem.verifierMachine.tm.Λ)
    (source : List Bool) (slot : ℕ) :
    (labelProgram problem palette label).run (source, slot) =
      ((TM2TotalStepCircuit.labelTest
        problem.verifierMachine.tm
        (problem.verifierStackPolynomial.eval source.length)
        label).reindex (palette.oldToCanonical _)).postfixTokens := by
  have hinput :=
    VerifierCanonicalInitialRelationSemantics.reindex_input_wire
      problem.verifierMachine.tm palette
      (problem.verifierStackPolynomial.eval source.length)
      (.inl (some label))
  change [(2, (palette.label (some label)).val)] =
    ((BooleanExpression.input
      (TM2FiniteControlCircuit.wire
        problem.verifierMachine.tm
        (problem.verifierStackPolynomial.eval source.length)
        (.inl (some label)))).reindex
          (palette.oldToCanonical _)).postfixTokens
  rw [hinput]
  rfl

/-- Physical cascade on the fixed list of labels, at a source and
binary stack slot. -/
noncomputable def programAux
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (branch : problem.verifierMachine.tm.Λ →
      Program (List Bool × ℕ) (List (ℕ × ℕ)) I L)
    (fallback : Program (List Bool × ℕ)
      (List (ℕ × ℕ)) I L) :
    List problem.verifierMachine.tm.Λ →
      Program (List Bool × ℕ) (List (ℕ × ℕ)) I L
  | [] => fallback
  | label :: rest =>
      PostfixConditionalEquality.conditional.comp
        (((labelProgram problem palette label).fanout
          (branch label)).fanout
          (programAux problem palette branch fallback rest))

/-- Local exact postfix correctness of the cascade. Its branch
premises are required only at the selected source-and-slot context,
so a cell client need only be proved on valid public slots. -/
theorem programAux_totalStepAux
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (branch : problem.verifierMachine.tm.Λ →
      Program (List Bool × ℕ) (List (ℕ × ℕ)) I L)
    (fallback : Program (List Bool × ℕ)
      (List (ℕ × ℕ)) I L)
    (source : List Bool) (slot : ℕ)
    (bit : BitIndex problem.verifierMachine.tm
      (problem.verifierStackPolynomial.eval source.length))
    (hbranch : ∀ label,
      (branch label).run (source, slot) =
        (((stepAtLabel problem.verifierMachine.tm
          (problem.verifierStackPolynomial.eval source.length)
          label)
          (liftBit problem.verifierMachine.tm
            (problem.verifierStackPolynomial.eval source.length)
            (workingCapacity problem.verifierMachine.tm
              (problem.verifierStackPolynomial.eval source.length))
            (width_le_workingCapacity _ _) bit)).reindex
              (palette.oldToCanonical _)).postfixTokens)
    (hfallback : fallback.run (source, slot) =
      (BooleanExpression.input (palette.wire _ bit)).postfixTokens)
    (labels : List problem.verifierMachine.tm.Λ) :
    (programAux problem palette branch fallback labels).run
        (source, slot) =
      ((TM2TotalStepCircuit.totalStepFormulaAux
        problem.verifierMachine.tm
        (problem.verifierStackPolynomial.eval source.length)
        bit labels).reindex
          (palette.oldToCanonical _)).postfixTokens := by
  induction labels with
  | nil =>
      rw [programAux, TM2TotalStepCircuit.totalStepFormulaAux]
      rw [VerifierCanonicalInitialRelationSemantics.reindex_input_wire]
      exact hfallback
  | cons label rest ih =>
      change PostfixConditionalEquality.conditional.run
        (((labelProgram problem palette label).run
          (source, slot),
          (branch label).run (source, slot)),
          (programAux problem palette branch fallback rest).run
            (source, slot)) = _
      rw [labelProgram_tokens, hbranch label, ih]
      rw [TM2TotalStepCircuit.totalStepFormulaAux,
        BooleanExpression.reindex_cond]
      exact PostfixConditionalEquality.conditional_tokens _ _ _

/-- Full fixed-machine label selection at one output bit. -/
noncomputable def program
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (branch : problem.verifierMachine.tm.Λ →
      Program (List Bool × ℕ) (List (ℕ × ℕ)) I L)
    (fallback : Program (List Bool × ℕ)
      (List (ℕ × ℕ)) I L) :
    Program (List Bool × ℕ) (List (ℕ × ℕ)) I L :=
  programAux problem palette branch fallback
    (TM2TotalStepCircuit.labelList
      problem.verifierMachine.tm)

theorem program_totalStep
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (branch : problem.verifierMachine.tm.Λ →
      Program (List Bool × ℕ) (List (ℕ × ℕ)) I L)
    (fallback : Program (List Bool × ℕ)
      (List (ℕ × ℕ)) I L)
    (source : List Bool) (slot : ℕ)
    (bit : BitIndex problem.verifierMachine.tm
      (problem.verifierStackPolynomial.eval source.length))
    (hbranch : ∀ label,
      (branch label).run (source, slot) =
        (((stepAtLabel problem.verifierMachine.tm
          (problem.verifierStackPolynomial.eval source.length)
          label)
          (liftBit problem.verifierMachine.tm
            (problem.verifierStackPolynomial.eval source.length)
            (workingCapacity problem.verifierMachine.tm
              (problem.verifierStackPolynomial.eval source.length))
            (width_le_workingCapacity _ _) bit)).reindex
              (palette.oldToCanonical _)).postfixTokens)
    (hfallback : fallback.run (source, slot) =
      (BooleanExpression.input (palette.wire _ bit)).postfixTokens) :
    (program problem palette branch fallback).run
        (source, slot) =
      (VerifierCanonicalTransitionSemantics.stepBit
        problem.verifierMachine.tm palette
        (problem.verifierStackPolynomial.eval source.length)
        bit).postfixTokens := by
  exact programAux_totalStepAux problem palette branch fallback
    source slot bit hbranch hfallback _

end Undec.Core.Holant.Problem.VerifierCanonicalStepCascadePostfix
