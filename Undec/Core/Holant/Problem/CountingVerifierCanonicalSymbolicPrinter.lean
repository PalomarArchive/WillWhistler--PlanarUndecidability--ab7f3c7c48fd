module

public import Undec.Core.Holant.Problem.CountingVerifierCanonicalSymbolicReadPostfix

/-!
# Proof-carrying physical printer for a symbolic TM2 configuration

One fixed verifier instruction is simulated symbolically on a working
buffer larger than the public row. The printer carries actual TM2
programs for each finite label, state, and cell category, together
with exact postfix correctness. Its initial instance reads the public
canonical row, using fixed wires for control bits and a source-paid
width test for working-buffer cells.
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
local notation "T" => prodBitEncoding N N
local notation "L" => listBitEncoding T
local notation "B" => bitstringEncoding
local notation "I" => prodBitEncoding B N

/-- A source-paid physical printer for every bit of a source-indexed
symbolic working configuration. The numeric slot is ignored on fixed
control bits and used for stack-cell bits. -/
structure Printer
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) where
  symbolic :
    VerifierCanonicalSymbolicPushPostfix.SymbolicFamily
      problem palette
  label : Option problem.verifierMachine.tm.Λ →
    Program (List Bool × ℕ) (List (ℕ × ℕ)) I L
  state : problem.verifierMachine.tm.σ →
    Program (List Bool × ℕ) (List (ℕ × ℕ)) I L
  cell : CellKind problem.verifierMachine.tm →
    Program (List Bool × ℕ) (List (ℕ × ℕ)) I L
  label_ok : ∀ value source slot,
    (label value).run (source, slot) =
      (symbolic source (.inl value)).postfixTokens
  state_ok : ∀ value source slot,
    (state value).run (source, slot) =
      (symbolic source (.inr (.inl value))).postfixTokens
  cell_ok : ∀ value source
    (slot : Fin (workingCapacity problem.verifierMachine.tm
      (problem.verifierStackPolynomial.eval source.length))),
    (cell value).run (source, slot.val) =
      (symbolic source (.inr (.inr
        ⟨value.1, slot, value.2⟩))).postfixTokens

/-- The old symbolic public-row input transported onto canonical
input wires. -/
noncomputable def initialSymbolic
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    VerifierCanonicalSymbolicPushPostfix.SymbolicFamily
      problem palette :=
  fun source bit =>
    ((fromPublicRow problem.verifierMachine.tm
      (problem.verifierStackPolynomial.eval source.length)
      (workingCapacity problem.verifierMachine.tm
        (problem.verifierStackPolynomial.eval source.length)))
      bit).reindex
        (palette.oldToCanonical _)

/-- Fixed canonical label input token, independent of source and
working-buffer slot. -/
noncomputable def initialLabel
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (value : Option problem.verifierMachine.tm.Λ) :
    Program (List Bool × ℕ) (List (ℕ × ℕ)) I L :=
  constant I L [(2, (palette.label value).val)]

/-- Fixed canonical internal-state input token. -/
noncomputable def initialState
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (value : problem.verifierMachine.tm.σ) :
    Program (List Bool × ℕ) (List (ℕ × ℕ)) I L :=
  constant I L
    [(2, palette.labelCount + (palette.state value).val)]

/-- Actual physical starting printer for the temporary working
buffer of one verifier step. -/
noncomputable def initial
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    Printer problem palette where
  symbolic := initialSymbolic problem palette
  label := initialLabel problem palette
  state := initialState problem palette
  cell := VerifierCanonicalWorkingCellPostfix.program
    problem palette
  label_ok := by
    intro value source slot
    have hinput :=
      VerifierCanonicalInitialRelationSemantics.reindex_input_wire
        problem.verifierMachine.tm palette
        (problem.verifierStackPolynomial.eval source.length)
        (.inl value)
    change [(2, (palette.label value).val)] =
      ((BooleanExpression.input
        (TM2FiniteControlCircuit.wire
          problem.verifierMachine.tm
          (problem.verifierStackPolynomial.eval source.length)
          (.inl value))).reindex
            (palette.oldToCanonical _)).postfixTokens
    rw [hinput]
    rfl
  state_ok := by
    intro value source slot
    have hinput :=
      VerifierCanonicalInitialRelationSemantics.reindex_input_wire
        problem.verifierMachine.tm palette
        (problem.verifierStackPolynomial.eval source.length)
        (.inr (.inl value))
    change [(2, palette.labelCount +
      (palette.state value).val)] =
      ((BooleanExpression.input
        (TM2FiniteControlCircuit.wire
          problem.verifierMachine.tm
          (problem.verifierStackPolynomial.eval source.length)
          (.inr (.inl value)))).reindex
            (palette.oldToCanonical _)).postfixTokens
    rw [hinput]
    rfl
  cell_ok := by
    intro value source slot
    simpa [initialSymbolic, fromPublicRow] using
      (VerifierCanonicalWorkingCellPostfix.program_extendedStackBit
        problem palette value source slot)

end Undec.Core.Holant.Problem.VerifierCanonicalSymbolicPrinter
