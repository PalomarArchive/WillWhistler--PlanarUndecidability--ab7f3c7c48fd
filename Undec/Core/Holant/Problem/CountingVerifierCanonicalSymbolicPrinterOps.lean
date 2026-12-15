module

public import Undec.Core.Holant.Problem.CountingVerifierCanonicalSymbolicPrinter

/-!
# Physical symbolic-configuration updates for TM2 instructions

Push, load, peek, and pop transform a proof-carrying source-paid
printer into another one. Each operation composes actual structured
TM2 programs and retains exact postfix correctness for every label,
state, and valid working-buffer cell.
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
open Undec.Core.Holant.Problem.BooleanExpression

local notation "N" => natBitEncoding
private abbrev T := prodBitEncoding N N
private abbrev L := listBitEncoding T
local notation "B" => bitstringEncoding
local notation "I" => prodBitEncoding B N

/-- Physical symbolic push. -/
noncomputable def Printer.push
    {problem : CountingProblem}
    {palette : Palette problem.verifierMachine.tm}
    (printer : Printer problem palette)
    (target : problem.verifierMachine.tm.K)
    (write : problem.verifierMachine.tm.σ →
      ReachableStackSymbol problem.verifierMachine.tm target) :
    Printer problem palette where
  symbolic := fun source =>
    TM2SymbolicPush.push problem.verifierMachine.tm
      (workingCapacity problem.verifierMachine.tm
        (problem.verifierStackPolynomial.eval source.length))
      (palette.dimension
        (problem.verifierStackPolynomial.eval source.length))
      (printer.symbolic source) target write
  label := printer.label
  state := printer.state
  cell := fun cell =>
    VerifierCanonicalSymbolicPushPostfix.program
      problem target write cell printer.state printer.cell
  label_ok := by
    intro value source slot
    simpa [TM2SymbolicPush.push] using
      (printer.label_ok value source slot)
  state_ok := by
    intro value source slot
    simpa [TM2SymbolicPush.push] using
      (printer.state_ok value source slot)
  cell_ok := by
    intro value source slot
    exact VerifierCanonicalSymbolicPushPostfix.program_push_cell
      problem palette printer.symbolic target write value
      printer.state printer.cell
      printer.state_ok printer.cell_ok source slot

/-- Physical symbolic load of the finite internal state. -/
noncomputable def Printer.load
    {problem : CountingProblem}
    {palette : Palette problem.verifierMachine.tm}
    (printer : Printer problem palette)
    (update : problem.verifierMachine.tm.σ →
      problem.verifierMachine.tm.σ) :
    Printer problem palette where
  symbolic := fun source =>
    TM2SymbolicConfiguration.load
      problem.verifierMachine.tm
      (workingCapacity problem.verifierMachine.tm
        (problem.verifierStackPolynomial.eval source.length))
      (palette.dimension
        (problem.verifierStackPolynomial.eval source.length))
      (printer.symbolic source) update
  label := printer.label
  state := fun out => by
    letI : Fintype problem.verifierMachine.tm.σ :=
      problem.verifierMachine.tm.σFin
    exact VerifierCanonicalSymbolicLookupPostfix.program I
      update out printer.state
  cell := printer.cell
  label_ok := by
    intro value source slot
    simpa [TM2SymbolicConfiguration.load] using
      (printer.label_ok value source slot)
  state_ok := by
    intro value source slot
    letI : Fintype problem.verifierMachine.tm.σ :=
      problem.verifierMachine.tm.σFin
    have h :=
      VerifierCanonicalSymbolicLookupPostfix.program_symbolicLookup
        I update value printer.state
        (fun context => palette.dimension
          (problem.verifierStackPolynomial.eval context.1.length))
        (fun context internal =>
          printer.symbolic context.1 (.inr (.inl internal)))
        (fun internal context =>
          printer.state_ok internal context.1 context.2)
        (source, slot)
    change _ =
      (symbolicLookup update value
        (fun internal => printer.symbolic source
          (.inr (.inl internal)))).postfixTokens
    exact h
  cell_ok := by
    intro value source slot
    simpa [TM2SymbolicConfiguration.load] using
      (printer.cell_ok value source slot)

/-- Physical symbolic peek: the stack stays fixed and its top
updates the internal state through a finite table. -/
noncomputable def Printer.peek
    {problem : CountingProblem}
    {palette : Palette problem.verifierMachine.tm}
    (printer : Printer problem palette)
    (target : problem.verifierMachine.tm.K)
    (read : problem.verifierMachine.tm.σ →
      Option (problem.verifierMachine.tm.Γ target) →
        problem.verifierMachine.tm.σ) :
    Printer problem palette where
  symbolic := fun source =>
    TM2SymbolicPeek.peek problem.verifierMachine.tm
      (workingCapacity problem.verifierMachine.tm
        (problem.verifierStackPolynomial.eval source.length))
      (palette.dimension
        (problem.verifierStackPolynomial.eval source.length))
      (workingCapacity_positive _ _)
      (printer.symbolic source) target read
  label := printer.label
  state := fun out =>
    VerifierCanonicalSymbolicReadPostfix.stateProgram
      problem target read out printer.state printer.cell
  cell := printer.cell
  label_ok := by
    intro value source slot
    simpa [TM2SymbolicPeek.peek] using
      (printer.label_ok value source slot)
  state_ok := by
    intro value source slot
    have h :=
      VerifierCanonicalSymbolicReadPostfix.stateProgram_tokens
        problem palette printer.symbolic target read value
        printer.state printer.cell
        printer.state_ok printer.cell_ok source slot
    simpa [TM2SymbolicPeek.peek] using h
  cell_ok := by
    intro value source slot
    simpa [TM2SymbolicPeek.peek] using
      (printer.cell_ok value source slot)

/-- Physical symbolic pop: the stack shifts up and its old top
updates the internal state. -/
noncomputable def Printer.pop
    {problem : CountingProblem}
    {palette : Palette problem.verifierMachine.tm}
    (printer : Printer problem palette)
    (target : problem.verifierMachine.tm.K)
    (read : problem.verifierMachine.tm.σ →
      Option (problem.verifierMachine.tm.Γ target) →
        problem.verifierMachine.tm.σ) :
    Printer problem palette where
  symbolic := fun source =>
    TM2SymbolicPop.pop problem.verifierMachine.tm
      (workingCapacity problem.verifierMachine.tm
        (problem.verifierStackPolynomial.eval source.length))
      (palette.dimension
        (problem.verifierStackPolynomial.eval source.length))
      (workingCapacity_positive _ _)
      (printer.symbolic source) target read
  label := printer.label
  state := fun out =>
    VerifierCanonicalSymbolicReadPostfix.stateProgram
      problem target read out printer.state printer.cell
  cell := fun cell =>
    VerifierCanonicalSymbolicPopPostfix.program
      problem target cell printer.cell
  label_ok := by
    intro value source slot
    simpa [TM2SymbolicPop.pop] using
      (printer.label_ok value source slot)
  state_ok := by
    intro value source slot
    have h :=
      VerifierCanonicalSymbolicReadPostfix.stateProgram_tokens
        problem palette printer.symbolic target read value
        printer.state printer.cell
        printer.state_ok printer.cell_ok source slot
    simpa [TM2SymbolicPop.pop] using h
  cell_ok := by
    intro value source slot
    exact VerifierCanonicalSymbolicPopPostfix.program_pop_cell
      problem palette printer.symbolic target read value
      printer.cell printer.cell_ok source slot

end Undec.Core.Holant.Problem.VerifierCanonicalSymbolicPrinter
