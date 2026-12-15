module

public import Undec.Core.Holant.Problem.CountingVerifierCanonicalSymbolicControlPostfix

/-!
# Physical symbolic TM2 branch selection

The branch test is a fixed Boolean lookup on the current symbolic
state. A physical conditional combines the test stream with each
output-bit stream of the two recursively compiled branches. The
construction preserves exact formula syntax for every bit.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.VerifierCanonicalSymbolicPrinter

open scoped Classical
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2CanonicalBitIndex
open Undec.Core.Holant.Problem.TM2SymbolicMachineStep
open Undec.Core.Holant.Problem.TM2SymbolicConfiguration
open Undec.Core.Holant.Problem.TM2SymbolicControl
open Undec.Core.Holant.Problem.BooleanExpression

local notation "N" => natBitEncoding
local notation "T" => prodBitEncoding N N
local notation "L" => listBitEncoding T
local notation "B" => bitstringEncoding
local notation "I" => prodBitEncoding B N

/-- Physical conditional on three incoming source-and-slot stream
programs. -/
noncomputable def conditionalProgram
    (test yes no :
      Program (List Bool × ℕ) (List (ℕ × ℕ)) I L) :
    Program (List Bool × ℕ) (List (ℕ × ℕ)) I L :=
  PostfixConditionalEquality.conditional.comp
    ((test.fanout yes).fanout no)

theorem conditionalProgram_tokens
    (test yes no :
      Program (List Bool × ℕ) (List (ℕ × ℕ)) I L)
    {inputs : ℕ}
    (testFormula yesFormula noFormula :
      BooleanExpression inputs)
    (context : List Bool × ℕ)
    (htest : test.run context = testFormula.postfixTokens)
    (hyes : yes.run context = yesFormula.postfixTokens)
    (hno : no.run context = noFormula.postfixTokens) :
    (conditionalProgram test yes no).run context =
      (BooleanExpression.cond testFormula yesFormula
        noFormula).postfixTokens := by
  change PostfixConditionalEquality.conditional.run
    ((test.run context, yes.run context),
      no.run context) = _
  rw [htest, hyes, hno]
  exact PostfixConditionalEquality.conditional_tokens _ _ _

/-- Select two whole symbolic printer states using a physically
printed, source-indexed Boolean test. -/
noncomputable def Printer.select
    {problem : CountingProblem}
    {palette : Palette problem.verifierMachine.tm}
    (first second : Printer problem palette)
    (test : (source : List Bool) → BooleanExpression
      (palette.dimension
        (problem.verifierStackPolynomial.eval source.length)))
    (testProgram : Program (List Bool × ℕ)
      (List (ℕ × ℕ)) I L)
    (htest : ∀ source slot,
      testProgram.run (source, slot) =
        (test source).postfixTokens) :
    Printer problem palette where
  symbolic := fun source =>
    TM2SymbolicControl.select problem.verifierMachine.tm
      (workingCapacity problem.verifierMachine.tm
        (problem.verifierStackPolynomial.eval source.length))
      (palette.dimension
        (problem.verifierStackPolynomial.eval source.length))
      (test source)
      (first.symbolic source) (second.symbolic source)
  label := fun value =>
    conditionalProgram testProgram
      (first.label value) (second.label value)
  state := fun value =>
    conditionalProgram testProgram
      (first.state value) (second.state value)
  cell := fun value =>
    conditionalProgram testProgram
      (first.cell value) (second.cell value)
  label_ok := by
    intro value source slot
    exact conditionalProgram_tokens testProgram
      (first.label value) (second.label value)
      (test source)
      (first.symbolic source (.inl value))
      (second.symbolic source (.inl value))
      (source, slot)
      (htest source slot)
      (first.label_ok value source slot)
      (second.label_ok value source slot)
  state_ok := by
    intro value source slot
    exact conditionalProgram_tokens testProgram
      (first.state value) (second.state value)
      (test source)
      (first.symbolic source (.inr (.inl value)))
      (second.symbolic source (.inr (.inl value)))
      (source, slot)
      (htest source slot)
      (first.state_ok value source slot)
      (second.state_ok value source slot)
  cell_ok := by
    intro value source slot
    exact conditionalProgram_tokens testProgram
      (first.cell value) (second.cell value)
      (test source)
      (first.symbolic source (.inr (.inr
        ⟨value.1, slot, value.2⟩)))
      (second.symbolic source (.inr (.inr
        ⟨value.1, slot, value.2⟩)))
      (source, slot.val)
      (htest source slot.val)
      (first.cell_ok value source slot)
      (second.cell_ok value source slot)

/-- Fixed state-dependent branch-test stream. -/
noncomputable def branchTestProgram
    {problem : CountingProblem}
    {palette : Palette problem.verifierMachine.tm}
    (printer : Printer problem palette)
    (condition : problem.verifierMachine.tm.σ → Bool) :
    Program (List Bool × ℕ) (List (ℕ × ℕ)) I L := by
  letI : Fintype problem.verifierMachine.tm.σ :=
    problem.verifierMachine.tm.σFin
  exact VerifierCanonicalSymbolicLookupPostfix.program I
    condition true printer.state

theorem branchTestProgram_tokens
    {problem : CountingProblem}
    {palette : Palette problem.verifierMachine.tm}
    (printer : Printer problem palette)
    (condition : problem.verifierMachine.tm.σ → Bool)
    (source : List Bool) (slot : ℕ) :
    (branchTestProgram printer condition).run
        (source, slot) =
      (TM2SymbolicControl.branchCondition
        problem.verifierMachine.tm
        (workingCapacity problem.verifierMachine.tm
          (problem.verifierStackPolynomial.eval source.length))
        (palette.dimension
          (problem.verifierStackPolynomial.eval source.length))
        (printer.symbolic source) condition).postfixTokens := by
  letI : Fintype problem.verifierMachine.tm.σ :=
    problem.verifierMachine.tm.σFin
  have h :=
    VerifierCanonicalSymbolicLookupPostfix.program_symbolicLookup
      I condition true printer.state
      (fun context => palette.dimension
        (problem.verifierStackPolynomial.eval context.1.length))
      (fun context internal =>
        printer.symbolic context.1 (.inr (.inl internal)))
      (fun internal context =>
        printer.state_ok internal context.1 context.2)
      (source, slot)
  change _ =
    (symbolicLookup condition true
      (fun internal => printer.symbolic source
        (.inr (.inl internal)))).postfixTokens
  exact h

/-- Compile the full fixed-state branch node from two physical
symbolic branch printers. -/
noncomputable def Printer.branch
    {problem : CountingProblem}
    {palette : Palette problem.verifierMachine.tm}
    (incoming first second : Printer problem palette)
    (condition : problem.verifierMachine.tm.σ → Bool) :
    Printer problem palette :=
  first.select second
    (fun source =>
      TM2SymbolicControl.branchCondition
        problem.verifierMachine.tm
        (workingCapacity problem.verifierMachine.tm
          (problem.verifierStackPolynomial.eval source.length))
        (palette.dimension
          (problem.verifierStackPolynomial.eval source.length))
        (incoming.symbolic source) condition)
    (branchTestProgram incoming condition)
    (branchTestProgram_tokens incoming condition)

end Undec.Core.Holant.Problem.VerifierCanonicalSymbolicPrinter
