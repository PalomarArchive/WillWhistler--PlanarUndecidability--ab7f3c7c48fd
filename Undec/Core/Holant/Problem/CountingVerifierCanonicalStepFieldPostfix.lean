module

public import Undec.Core.Holant.Problem.CountingVerifierCanonicalStepCascadePostfix
public import Undec.Core.Holant.Problem.CountingTM2CanonicalCellWireProgram

/-!
# Physical canonical next-row bit printers by field

Each fixed machine label has a checked symbolic statement printer.
The source-and-slot label cascade selects its output formula or the
stationary halted-row fallback. Fixed label/state fields use fixed
canonical input wires; a cell field uses source-paid slot arithmetic.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.VerifierCanonicalStepFieldPostfix

open scoped Classical
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2CanonicalBitIndex
open Undec.Core.Holant.Problem.TM2BoundaryStepCircuit
open Undec.Core.Holant.Problem.TM2SymbolicMachineStep
open Undec.Core.Holant.Problem.TM2SymbolicReindex
open Undec.Core.Holant.Problem.VerifierCanonicalSymbolicPrinter
open Undec.Core.Holant.Problem.VerifierCanonicalStepStatementPrinter
open Undec.Core.Holant.Problem.VerifierCanonicalStepCascadePostfix
open Undec.Core.Holant.Problem.BooleanExpression

local notation "N" => natBitEncoding
local notation "T" => prodBitEncoding N N
local notation "L" => listBitEncoding T
local notation "B" => bitstringEncoding
local notation "I" => prodBitEncoding B N

/-- Physical next-step formula stream for one fixed label bit. -/
noncomputable def labelProgram
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (value : Option problem.verifierMachine.tm.Λ) :
    Program (List Bool × ℕ) (List (ℕ × ℕ)) I L :=
  VerifierCanonicalStepCascadePostfix.program problem palette
    (fun label =>
      (statementPrinter problem palette label).label value)
    (VerifierCanonicalSymbolicPrinter.initialLabel
      problem palette value)

theorem labelProgram_tokens
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (value : Option problem.verifierMachine.tm.Λ)
    (source : List Bool) (slot : ℕ) :
    (labelProgram problem palette value).run (source, slot) =
      (VerifierCanonicalTransitionSemantics.stepBit
        problem.verifierMachine.tm palette
        (problem.verifierStackPolynomial.eval source.length)
        (.inl value)).postfixTokens := by
  apply VerifierCanonicalStepCascadePostfix.program_totalStep
  · intro label
    have h := (statementPrinter problem palette label).label_ok
      value source slot
    rw [statementPrinter_symbolic] at h
    simpa [mapSymbolic, liftBit] using h
  · rfl

/-- Physical next-step formula stream for one fixed internal-state
bit. -/
noncomputable def stateProgram
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (value : problem.verifierMachine.tm.σ) :
    Program (List Bool × ℕ) (List (ℕ × ℕ)) I L :=
  VerifierCanonicalStepCascadePostfix.program problem palette
    (fun label =>
      (statementPrinter problem palette label).state value)
    (VerifierCanonicalSymbolicPrinter.initialState
      problem palette value)

theorem stateProgram_tokens
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (value : problem.verifierMachine.tm.σ)
    (source : List Bool) (slot : ℕ) :
    (stateProgram problem palette value).run (source, slot) =
      (VerifierCanonicalTransitionSemantics.stepBit
        problem.verifierMachine.tm palette
        (problem.verifierStackPolynomial.eval source.length)
        (.inr (.inl value))).postfixTokens := by
  apply VerifierCanonicalStepCascadePostfix.program_totalStep
  · intro label
    have h := (statementPrinter problem palette label).state_ok
      value source slot
    rw [statementPrinter_symbolic] at h
    simpa [mapSymbolic, liftBit] using h
  · rfl

/-- Halted-row fallback for a source-and-slot canonical cell bit. -/
noncomputable def cellFallback
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (cell : CellKind problem.verifierMachine.tm) :
    Program (List Bool × ℕ) (List (ℕ × ℕ)) I L :=
  (TM2CanonicalCellWireProgram.inputToken
    problem.verifierMachine.tm palette cell).comp
      (projectSecond B N)

/-- Physical next-step formula stream for one fixed cell category and
source-paid binary stack slot. -/
noncomputable def cellProgram
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (cell : CellKind problem.verifierMachine.tm) :
    Program (List Bool × ℕ) (List (ℕ × ℕ)) I L :=
  VerifierCanonicalStepCascadePostfix.program problem palette
    (fun label =>
      (statementPrinter problem palette label).cell cell)
    (cellFallback problem palette cell)

theorem cellProgram_tokens
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (cell : CellKind problem.verifierMachine.tm)
    (source : List Bool)
    (slot : Fin
      (problem.verifierStackPolynomial.eval source.length)) :
    (cellProgram problem palette cell).run
        (source, slot.val) =
      (VerifierCanonicalTransitionSemantics.stepBit
        problem.verifierMachine.tm palette
        (problem.verifierStackPolynomial.eval source.length)
        (.inr (.inr
          ⟨cell.1, slot, cell.2⟩))).postfixTokens := by
  apply VerifierCanonicalStepCascadePostfix.program_totalStep
  · intro label
    let workingSlot : Fin
        (workingCapacity problem.verifierMachine.tm
          (problem.verifierStackPolynomial.eval source.length)) :=
      ⟨slot.val, lt_of_lt_of_le slot.isLt
        (width_le_workingCapacity _ _)⟩
    have h := (statementPrinter problem palette label).cell_ok
      cell source workingSlot
    rw [statementPrinter_symbolic] at h
    simpa [workingSlot, mapSymbolic, liftBit] using h
  · exact TM2CanonicalCellWireProgram.inputToken_eq_postfix
      problem.verifierMachine.tm palette
      (problem.verifierStackPolynomial.eval source.length)
      slot cell

end Undec.Core.Holant.Problem.VerifierCanonicalStepFieldPostfix
