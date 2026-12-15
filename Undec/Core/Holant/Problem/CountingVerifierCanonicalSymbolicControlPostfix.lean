module

public import Undec.Core.Holant.Problem.CountingVerifierCanonicalSymbolicPrinterOps

/-!
# Physical symbolic TM2 control-label updates

The fixed statement's `goto` label is a finite lookup of the
symbolic state. A `halt` label is a fixed Boolean constant. Both
updates preserve the physical state and stack-cell stream families.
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

/-- Physical symbolic state-dependent goto. -/
noncomputable def Printer.goto
    {problem : CountingProblem}
    {palette : Palette problem.verifierMachine.tm}
    (printer : Printer problem palette)
    (jump : problem.verifierMachine.tm.σ →
      problem.verifierMachine.tm.Λ) :
    Printer problem palette where
  symbolic := fun source =>
    TM2SymbolicControl.relabel
      problem.verifierMachine.tm
      (workingCapacity problem.verifierMachine.tm
        (problem.verifierStackPolynomial.eval source.length))
      (palette.dimension
        (problem.verifierStackPolynomial.eval source.length))
      (printer.symbolic source)
      (TM2SymbolicControl.gotoLabelSignal
        problem.verifierMachine.tm
        (workingCapacity problem.verifierMachine.tm
          (problem.verifierStackPolynomial.eval source.length))
        (palette.dimension
          (problem.verifierStackPolynomial.eval source.length))
        (printer.symbolic source) jump)
  label := fun value => by
    letI : Fintype problem.verifierMachine.tm.σ :=
      problem.verifierMachine.tm.σFin
    exact VerifierCanonicalSymbolicLookupPostfix.program I
      (fun internal => some (jump internal)) value
      printer.state
  state := printer.state
  cell := printer.cell
  label_ok := by
    intro value source slot
    letI : Fintype problem.verifierMachine.tm.σ :=
      problem.verifierMachine.tm.σFin
    have h :=
      VerifierCanonicalSymbolicLookupPostfix.program_symbolicLookup
        I (fun internal => some (jump internal)) value
        printer.state
        (fun context => palette.dimension
          (problem.verifierStackPolynomial.eval context.1.length))
        (fun context internal =>
          printer.symbolic context.1 (.inr (.inl internal)))
        (fun internal context =>
          printer.state_ok internal context.1 context.2)
        (source, slot)
    change _ =
      (symbolicLookup (fun internal => some (jump internal))
        value (fun internal => printer.symbolic source
          (.inr (.inl internal)))).postfixTokens
    exact h
  state_ok := by
    intro value source slot
    simpa [TM2SymbolicControl.relabel] using
      (printer.state_ok value source slot)
  cell_ok := by
    intro value source slot
    simpa [TM2SymbolicControl.relabel] using
      (printer.cell_ok value source slot)

/-- Physical symbolic halt with one fixed label constant for each
possible old control label. -/
noncomputable def Printer.halt
    {problem : CountingProblem}
    {palette : Palette problem.verifierMachine.tm}
    (printer : Printer problem palette) :
    Printer problem palette where
  symbolic := fun source =>
    TM2SymbolicControl.relabel
      problem.verifierMachine.tm
      (workingCapacity problem.verifierMachine.tm
        (problem.verifierStackPolynomial.eval source.length))
      (palette.dimension
        (problem.verifierStackPolynomial.eval source.length))
      (printer.symbolic source)
      (TM2SymbolicControl.haltLabelSignal
        problem.verifierMachine.tm
        (palette.dimension
          (problem.verifierStackPolynomial.eval source.length)))
  label := fun value =>
    constant I L
      (SymbolicCellPostfixProgram.boolToken
        (decide (none = value)))
  state := printer.state
  cell := printer.cell
  label_ok := by
    intro value source slot
    change SymbolicCellPostfixProgram.boolToken
      (decide (none = value)) =
      (TM2SymbolicControl.haltLabelSignal
        problem.verifierMachine.tm
        (palette.dimension
          (problem.verifierStackPolynomial.eval source.length))
        value).postfixTokens
    by_cases h : none = value <;>
      simp [SymbolicCellPostfixProgram.boolToken,
        TM2SymbolicControl.haltLabelSignal, h] <;> rfl
  state_ok := by
    intro value source slot
    simpa [TM2SymbolicControl.relabel] using
      (printer.state_ok value source slot)
  cell_ok := by
    intro value source slot
    simpa [TM2SymbolicControl.relabel] using
      (printer.cell_ok value source slot)

end Undec.Core.Holant.Problem.VerifierCanonicalSymbolicPrinter
