module

public import Undec.Core.Holant.Problem.CountingVerifierCanonicalSymbolicLookupPostfix
public import Undec.Core.Holant.Problem.CountingTM2SymbolicPush
public import Undec.Core.Holant.Complexity.Structured.Natural

/-!
# Physical symbolic push on a source-paid working-buffer cell

For the pushed stack, slot zero is a finite lookup of the current
symbolic state. A positive slot reads the previous symbolic cell at
`slot - 1`. Other stacks are unchanged. The source and slot are
retained in the actual TM2 program; the theorem assumes exact
incoming symbolic state/cell stream printers and proves the outgoing
cell stream is exact.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.VerifierCanonicalSymbolicPushPostfix

open scoped Classical
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2CanonicalBitIndex
open Undec.Core.Holant.Problem.TM2SymbolicMachineStep
open Undec.Core.Holant.Problem.TM2SymbolicConfiguration
open Undec.Core.Holant.Problem.TM2SymbolicPush
open Undec.Core.Holant.Problem.BooleanExpression

local notation "N" => natBitEncoding
local notation "T" => prodBitEncoding N N
local notation "L" => listBitEncoding T
local notation "B" => bitstringEncoding
local notation "I" => prodBitEncoding B N

noncomputable local instance (problem : CountingProblem) :
    Fintype problem.verifierMachine.tm.σ :=
  problem.verifierMachine.tm.σFin

/-- A source-indexed symbolic working configuration on canonical
public input wires. -/
abbrev SymbolicFamily
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :=
  (source : List Bool) →
    SymbolicCfg problem.verifierMachine.tm
      (workingCapacity problem.verifierMachine.tm
        (problem.verifierStackPolynomial.eval source.length))
      (palette.dimension
        (problem.verifierStackPolynomial.eval source.length))

/-- The fixed state-to-written-symbol lookup for the new top cell. -/
noncomputable def topLookup
    (problem : CountingProblem)
    (target : problem.verifierMachine.tm.K)
    (write : problem.verifierMachine.tm.σ →
      ReachableStackSymbol problem.verifierMachine.tm target)
    (candidate : Option
      (ReachableStackSymbol problem.verifierMachine.tm target))
    (state : problem.verifierMachine.tm.σ →
      Program (List Bool × ℕ) (List (ℕ × ℕ)) I L) :
    Program (List Bool × ℕ) (List (ℕ × ℕ)) I L := by
  letI : Fintype problem.verifierMachine.tm.σ :=
    problem.verifierMachine.tm.σFin
  exact VerifierCanonicalSymbolicLookupPostfix.program I
    (fun internal => some (write internal)) candidate state

/-- Actual physical stream constructor for one output cell kind. -/
noncomputable def program
    (problem : CountingProblem)
    (target : problem.verifierMachine.tm.K)
    (write : problem.verifierMachine.tm.σ →
      ReachableStackSymbol problem.verifierMachine.tm target)
    (cell : CellKind problem.verifierMachine.tm)
    (state : problem.verifierMachine.tm.σ →
      Program (List Bool × ℕ) (List (ℕ × ℕ)) I L)
    (oldCell : CellKind problem.verifierMachine.tm →
      Program (List Bool × ℕ) (List (ℕ × ℕ)) I L) :
    Program (List Bool × ℕ) (List (ℕ × ℕ)) I L := by
  rcases cell with ⟨k, candidate⟩
  by_cases hk : k = target
  · subst k
    let source : Program _ _ I B := projectFirst B N
    let slot : Program _ _ I N := projectSecond B N
    let zero : Program _ _ I boolBitEncoding :=
      equal.comp (slot.fanout (constant I N 0))
    let top : Program _ _ I L :=
      topLookup problem target write candidate state
    let previous : Program _ _ I N :=
      subtractSucc.comp
        (slot.fanout (constant I N 0))
    let shifted : Program _ _ I L :=
      (oldCell ⟨target, candidate⟩).comp
        (source.fanout previous)
    exact (selectByBool L).comp
      (zero.fanout (top.fanout shifted))
  · exact oldCell ⟨k, candidate⟩

@[simp] theorem program_target_run
    (problem : CountingProblem)
    (target : problem.verifierMachine.tm.K)
    (write : problem.verifierMachine.tm.σ →
      ReachableStackSymbol problem.verifierMachine.tm target)
    (candidate : Option
      (ReachableStackSymbol problem.verifierMachine.tm target))
    (state : problem.verifierMachine.tm.σ →
      Program (List Bool × ℕ) (List (ℕ × ℕ)) I L)
    (oldCell : CellKind problem.verifierMachine.tm →
      Program (List Bool × ℕ) (List (ℕ × ℕ)) I L)
    (source : List Bool) (slot : ℕ) :
    (program problem target write
      ⟨target, candidate⟩ state oldCell).run
        (source, slot) =
      if slot = 0 then
        (topLookup problem target write candidate state).run
          (source, slot)
      else (oldCell ⟨target, candidate⟩).run
        (source, slot - 1) := by
  by_cases hzero : slot = 0 <;>
    simp [program, hzero]

@[simp] theorem program_other_run
    (problem : CountingProblem)
    (target k : problem.verifierMachine.tm.K)
    (hk : k ≠ target)
    (write : problem.verifierMachine.tm.σ →
      ReachableStackSymbol problem.verifierMachine.tm target)
    (candidate : Option
      (ReachableStackSymbol problem.verifierMachine.tm k))
    (state : problem.verifierMachine.tm.σ →
      Program (List Bool × ℕ) (List (ℕ × ℕ)) I L)
    (oldCell : CellKind problem.verifierMachine.tm →
      Program (List Bool × ℕ) (List (ℕ × ℕ)) I L)
    (source : List Bool) (slot : ℕ) :
    (program problem target write
      ⟨k, candidate⟩ state oldCell).run (source, slot) =
      (oldCell ⟨k, candidate⟩).run (source, slot) := by
  simp [program, hk]

/-- A supplied physical state-signal family prints the exact
symbolic lookup for the pushed top symbol. -/
theorem topLookup_tokens
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (symbolic : SymbolicFamily problem palette)
    (target : problem.verifierMachine.tm.K)
    (write : problem.verifierMachine.tm.σ →
      ReachableStackSymbol problem.verifierMachine.tm target)
    (candidate : Option
      (ReachableStackSymbol problem.verifierMachine.tm target))
    (state : problem.verifierMachine.tm.σ →
      Program (List Bool × ℕ) (List (ℕ × ℕ)) I L)
    (hstate : ∀ internal source slot,
      (state internal).run (source, slot) =
        (symbolic source (.inr (.inl internal))).postfixTokens)
    (source : List Bool) (slot : ℕ) :
    (topLookup problem target write candidate state).run
        (source, slot) =
      (symbolicLookup
        (fun internal => some (write internal)) candidate
        (stateSignal (symbolic source))).postfixTokens := by
  letI : Fintype problem.verifierMachine.tm.σ :=
    problem.verifierMachine.tm.σFin
  exact VerifierCanonicalSymbolicLookupPostfix.program_symbolicLookup
    I (fun internal => some (write internal)) candidate state
    (fun context => palette.dimension
      (problem.verifierStackPolynomial.eval context.1.length))
    (fun context internal =>
      symbolic context.1 (.inr (.inl internal)))
    (fun value context => hstate value context.1 context.2)
    (source, slot)

/-- Exact physical cell stream after a symbolic push, assuming the
incoming symbolic state and cells have exact stream printers. -/
theorem program_push_cell
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (symbolic : SymbolicFamily problem palette)
    (target : problem.verifierMachine.tm.K)
    (write : problem.verifierMachine.tm.σ →
      ReachableStackSymbol problem.verifierMachine.tm target)
    (cell : CellKind problem.verifierMachine.tm)
    (state : problem.verifierMachine.tm.σ →
      Program (List Bool × ℕ) (List (ℕ × ℕ)) I L)
    (oldCell : CellKind problem.verifierMachine.tm →
      Program (List Bool × ℕ) (List (ℕ × ℕ)) I L)
    (hstate : ∀ internal source slot,
      (state internal).run (source, slot) =
        (symbolic source (.inr (.inl internal))).postfixTokens)
    (hcell : ∀ cell source
      (slot : Fin (workingCapacity problem.verifierMachine.tm
        (problem.verifierStackPolynomial.eval source.length))),
      (oldCell cell).run (source, slot.val) =
        (symbolic source
          (.inr (.inr
            ⟨cell.1, slot, cell.2⟩))).postfixTokens)
    (source : List Bool)
    (slot : Fin (workingCapacity problem.verifierMachine.tm
      (problem.verifierStackPolynomial.eval source.length))) :
    (program problem target write cell state oldCell).run
        (source, slot.val) =
      (TM2SymbolicPush.push problem.verifierMachine.tm
        (workingCapacity problem.verifierMachine.tm
          (problem.verifierStackPolynomial.eval source.length))
        (palette.dimension
          (problem.verifierStackPolynomial.eval source.length))
        (symbolic source) target write
        (.inr (.inr
          ⟨cell.1, slot, cell.2⟩))).postfixTokens := by
  rcases cell with ⟨k, candidate⟩
  by_cases hk : k = target
  · subst k
    rw [program_target_run]
    by_cases hzero : slot.val = 0
    · rw [ite_eq_left hzero]
      rw [topLookup_tokens problem palette symbolic
        target write candidate state hstate]
      simp [TM2SymbolicPush.push, hzero]
    · rw [ite_eq_right hzero]
      have hprev : slot.val - 1 <
          workingCapacity problem.verifierMachine.tm
            (problem.verifierStackPolynomial.eval source.length) := by
        omega
      have h := hcell ⟨target, candidate⟩ source
        ⟨slot.val - 1, hprev⟩
      simpa [TM2SymbolicPush.push, hzero] using h
  · rw [program_other_run problem target k hk]
    simpa [TM2SymbolicPush.push, hk] using
      (hcell ⟨k, candidate⟩ source slot)

end Undec.Core.Holant.Problem.VerifierCanonicalSymbolicPushPostfix
