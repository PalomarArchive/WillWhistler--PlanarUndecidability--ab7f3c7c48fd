module

public import Undec.Core.Holant.Problem.CountingVerifierCanonicalSymbolicPopPostfix
public import Undec.Core.Holant.Problem.CountingTM2SymbolicPeek

/-!
# Physical symbolic state update for TM2 peek and pop

The state update reads the old state and the top symbol of one fixed
stack. Both are finite one-hot fields. A physical source-and-slot
program fixes the top read at slot zero, then uses the checked
two-field symbolic lookup printer. The incoming state and cell
stream families remain explicit premises.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.VerifierCanonicalSymbolicReadPostfix

open scoped Classical
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2CanonicalBitIndex
open Undec.Core.Holant.Problem.TM2SymbolicMachineStep
open Undec.Core.Holant.Problem.TM2SymbolicConfiguration
open Undec.Core.Holant.Problem.TM2SymbolicPeek
open Undec.Core.Holant.Problem.BooleanExpression

local notation "N" => natBitEncoding
local notation "T" => prodBitEncoding N N
local notation "L" => listBitEncoding T
local notation "B" => bitstringEncoding
local notation "I" => prodBitEncoding B N

noncomputable local instance (problem : CountingProblem) :
    Fintype problem.verifierMachine.tm.σ :=
  problem.verifierMachine.tm.σFin

noncomputable local instance (problem : CountingProblem)
    (target : problem.verifierMachine.tm.K) :
    Fintype (ReachableStackSymbol
      problem.verifierMachine.tm target) :=
  reachableStackSymbolFintype problem.verifierMachine.tm target

/-- Read a supplied symbolic cell stream at physical slot zero while
retaining the public source and ignoring the caller's slot. -/
noncomputable def topProgram
    (problem : CountingProblem)
    (target : problem.verifierMachine.tm.K)
    (candidate : Option
      (ReachableStackSymbol problem.verifierMachine.tm target))
    (oldCell : CellKind problem.verifierMachine.tm →
      Program (List Bool × ℕ) (List (ℕ × ℕ)) I L) :
    Program (List Bool × ℕ) (List (ℕ × ℕ)) I L := by
  let source : Program _ _ I B := projectFirst B N
  let zero : Program _ _ I N := constant I N 0
  exact (oldCell ⟨target, candidate⟩).comp
    (source.fanout zero)

@[simp] theorem topProgram_run
    (problem : CountingProblem)
    (target : problem.verifierMachine.tm.K)
    (candidate : Option
      (ReachableStackSymbol problem.verifierMachine.tm target))
    (oldCell : CellKind problem.verifierMachine.tm →
      Program (List Bool × ℕ) (List (ℕ × ℕ)) I L)
    (source : List Bool) (slot : ℕ) :
    (topProgram problem target candidate oldCell).run
        (source, slot) =
      (oldCell ⟨target, candidate⟩).run (source, 0) := rfl

/-- Exact symbolic top signal under a supplied cell-stream family. -/
theorem topProgram_tokens
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (symbolic :
      VerifierCanonicalSymbolicPushPostfix.SymbolicFamily
        problem palette)
    (target : problem.verifierMachine.tm.K)
    (candidate : Option
      (ReachableStackSymbol problem.verifierMachine.tm target))
    (oldCell : CellKind problem.verifierMachine.tm →
      Program (List Bool × ℕ) (List (ℕ × ℕ)) I L)
    (hcell : ∀ cell source
      (index : Fin (workingCapacity problem.verifierMachine.tm
        (problem.verifierStackPolynomial.eval source.length))),
      (oldCell cell).run (source, index.val) =
        (symbolic source (.inr (.inr
          ⟨cell.1, index, cell.2⟩))).postfixTokens)
    (source : List Bool) (slot : ℕ) :
    (topProgram problem target candidate oldCell).run
        (source, slot) =
      (topSignal (symbolic source)
        (workingCapacity_positive
          problem.verifierMachine.tm
          (problem.verifierStackPolynomial.eval source.length))
        target candidate).postfixTokens := by
  rw [topProgram_run]
  exact hcell ⟨target, candidate⟩ source
    ⟨0, workingCapacity_positive _ _⟩

/-- Physical two-field state update for either peek or pop. -/
noncomputable def stateProgram
    (problem : CountingProblem)
    (target : problem.verifierMachine.tm.K)
    (read : problem.verifierMachine.tm.σ →
      Option (problem.verifierMachine.tm.Γ target) →
        problem.verifierMachine.tm.σ)
    (out : problem.verifierMachine.tm.σ)
    (state : problem.verifierMachine.tm.σ →
      Program (List Bool × ℕ) (List (ℕ × ℕ)) I L)
    (oldCell : CellKind problem.verifierMachine.tm →
      Program (List Bool × ℕ) (List (ℕ × ℕ)) I L) :
    Program (List Bool × ℕ) (List (ℕ × ℕ)) I L :=
  VerifierCanonicalSymbolicLookupPostfix.pairProgram I
    (finiteRead problem.verifierMachine.tm target read) out
    state (fun candidate =>
      topProgram problem target candidate oldCell)

/-- Exact canonical symbolic state formula shared by `peek` and
`pop`, with all incoming stream resources explicit. -/
theorem stateProgram_tokens
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (symbolic :
      VerifierCanonicalSymbolicPushPostfix.SymbolicFamily
        problem palette)
    (target : problem.verifierMachine.tm.K)
    (read : problem.verifierMachine.tm.σ →
      Option (problem.verifierMachine.tm.Γ target) →
        problem.verifierMachine.tm.σ)
    (out : problem.verifierMachine.tm.σ)
    (state : problem.verifierMachine.tm.σ →
      Program (List Bool × ℕ) (List (ℕ × ℕ)) I L)
    (oldCell : CellKind problem.verifierMachine.tm →
      Program (List Bool × ℕ) (List (ℕ × ℕ)) I L)
    (hstate : ∀ internal source slot,
      (state internal).run (source, slot) =
        (symbolic source (.inr (.inl internal))).postfixTokens)
    (hcell : ∀ cell source
      (index : Fin (workingCapacity problem.verifierMachine.tm
        (problem.verifierStackPolynomial.eval source.length))),
      (oldCell cell).run (source, index.val) =
        (symbolic source (.inr (.inr
          ⟨cell.1, index, cell.2⟩))).postfixTokens)
    (source : List Bool) (slot : ℕ) :
    (stateProgram problem target read out state oldCell).run
        (source, slot) =
      (symbolicLookupPair
        (finiteRead problem.verifierMachine.tm target read) out
        (stateSignal (symbolic source))
        (topSignal (symbolic source)
          (workingCapacity_positive _ _) target)).postfixTokens := by
  exact VerifierCanonicalSymbolicLookupPostfix.pairProgram_symbolicLookupPair
    I (finiteRead problem.verifierMachine.tm target read) out
    state (fun candidate =>
      topProgram problem target candidate oldCell)
    (fun context => palette.dimension
      (problem.verifierStackPolynomial.eval context.1.length))
    (fun context internal =>
      symbolic context.1 (.inr (.inl internal)))
    (fun context candidate =>
      topSignal (symbolic context.1)
        (workingCapacity_positive _ _) target candidate)
    (fun value context => hstate value context.1 context.2)
    (fun value context => topProgram_tokens problem palette
      symbolic target value oldCell hcell context.1 context.2)
    (source, slot)

end Undec.Core.Holant.Problem.VerifierCanonicalSymbolicReadPostfix
