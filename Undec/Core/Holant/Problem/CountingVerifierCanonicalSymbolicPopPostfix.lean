module

public import Undec.Core.Holant.Problem.CountingVerifierCanonicalSymbolicPushPostfix

/-!
# Physical symbolic pop on a source-paid working-buffer cell

The target stack's cell at slot `i` becomes the old cell at `i + 1`.
At the last temporary-buffer slot it becomes the fixed blank bit.
The capacity comparison is physically computed from the public
source-paid width and the verifier's fixed push budget.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.VerifierCanonicalSymbolicPopPostfix

open scoped Classical
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2CanonicalBitIndex
open Undec.Core.Holant.Problem.TM2SymbolicMachineStep
open Undec.Core.Holant.Problem.TM2SymbolicPop
open Undec.Core.Holant.Problem.SymbolicCellPostfixProgram
open Undec.Core.Holant.Problem.BooleanExpression

local notation "N" => natBitEncoding
local notation "T" => prodBitEncoding N N
local notation "L" => listBitEncoding T
local notation "B" => bitstringEncoding
local notation "I" => prodBitEncoding B N

/-- Binary temporary capacity, evaluated from the literal source
word and the fixed machine-wide push budget. -/
noncomputable def capacityProgram
    (problem : CountingProblem) :
    Program (List Bool × ℕ) ℕ I N := by
  let source : Program _ _ I B := projectFirst B N
  let width : Program _ _ I N :=
    unaryToBinary.comp
      ((VerifierDimensionsProgram.sourcePolynomial
        problem.verifierStackPolynomial).comp source)
  let bonus : Program _ _ I N :=
    constant I N
      (TM2FiniteAlphabet.machinePushBudget
        problem.verifierMachine.tm + 1)
  exact add.comp (width.fanout bonus)

@[simp] theorem capacityProgram_run
    (problem : CountingProblem)
    (source : List Bool) (slot : ℕ) :
    (capacityProgram problem).run (source, slot) =
      workingCapacity problem.verifierMachine.tm
        (problem.verifierStackPolynomial.eval source.length) := by
  simp [capacityProgram, workingCapacity,
    Nat.add_assoc]

/-- Physical pop update for one fixed cell category. -/
noncomputable def program
    (problem : CountingProblem)
    (target : problem.verifierMachine.tm.K)
    (cell : CellKind problem.verifierMachine.tm)
    (oldCell : CellKind problem.verifierMachine.tm →
      Program (List Bool × ℕ) (List (ℕ × ℕ)) I L) :
    Program (List Bool × ℕ) (List (ℕ × ℕ)) I L := by
  rcases cell with ⟨k, candidate⟩
  by_cases hk : k = target
  · subst k
    let source : Program _ _ I B := projectFirst B N
    let slot : Program _ _ I N := projectSecond B N
    let next : Program _ _ I N := successor.comp slot
    let inside : Program _ _ I boolBitEncoding :=
      lessThan.comp (next.fanout
        (capacityProgram problem))
    let shifted : Program _ _ I L :=
      (oldCell ⟨target, candidate⟩).comp
        (source.fanout next)
    let blank : Program _ _ I L :=
      constant I L (boolToken (decide (none = candidate)))
    exact (selectByBool L).comp
      (inside.fanout (shifted.fanout blank))
  · exact oldCell ⟨k, candidate⟩

@[simp] theorem program_target_run
    (problem : CountingProblem)
    (target : problem.verifierMachine.tm.K)
    (candidate : Option
      (ReachableStackSymbol problem.verifierMachine.tm target))
    (oldCell : CellKind problem.verifierMachine.tm →
      Program (List Bool × ℕ) (List (ℕ × ℕ)) I L)
    (source : List Bool) (slot : ℕ) :
    (program problem target ⟨target, candidate⟩ oldCell).run
        (source, slot) =
      if slot + 1 < workingCapacity
          problem.verifierMachine.tm
          (problem.verifierStackPolynomial.eval source.length) then
        (oldCell ⟨target, candidate⟩).run
          (source, slot + 1)
      else boolToken (decide (none = candidate)) := by
  simp [program]

@[simp] theorem program_other_run
    (problem : CountingProblem)
    (target k : problem.verifierMachine.tm.K)
    (hk : k ≠ target)
    (candidate : Option
      (ReachableStackSymbol problem.verifierMachine.tm k))
    (oldCell : CellKind problem.verifierMachine.tm →
      Program (List Bool × ℕ) (List (ℕ × ℕ)) I L)
    (source : List Bool) (slot : ℕ) :
    (program problem target ⟨k, candidate⟩ oldCell).run
        (source, slot) =
      (oldCell ⟨k, candidate⟩).run (source, slot) := by
  simp [program, hk]

/-- Exact outgoing symbolic cell stream for a physical pop, given
exact printers for all incoming cell streams. -/
theorem program_pop_cell
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (symbolic :
      VerifierCanonicalSymbolicPushPostfix.SymbolicFamily
        problem palette)
    (target : problem.verifierMachine.tm.K)
    (read : problem.verifierMachine.tm.σ →
      Option (problem.verifierMachine.tm.Γ target) →
        problem.verifierMachine.tm.σ)
    (cell : CellKind problem.verifierMachine.tm)
    (oldCell : CellKind problem.verifierMachine.tm →
      Program (List Bool × ℕ) (List (ℕ × ℕ)) I L)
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
    (program problem target cell oldCell).run
        (source, slot.val) =
      (TM2SymbolicPop.pop problem.verifierMachine.tm
        (workingCapacity problem.verifierMachine.tm
          (problem.verifierStackPolynomial.eval source.length))
        (palette.dimension
          (problem.verifierStackPolynomial.eval source.length))
        (workingCapacity_positive problem.verifierMachine.tm
          (problem.verifierStackPolynomial.eval source.length))
        (symbolic source) target read
        (.inr (.inr
          ⟨cell.1, slot, cell.2⟩))).postfixTokens := by
  rcases cell with ⟨k, candidate⟩
  by_cases hk : k = target
  · subst k
    rw [program_target_run]
    by_cases hnext : slot.val + 1 <
        workingCapacity problem.verifierMachine.tm
          (problem.verifierStackPolynomial.eval source.length)
    · rw [ite_eq_left hnext]
      have h := hcell ⟨target, candidate⟩ source
        ⟨slot.val + 1, hnext⟩
      simp only [TM2SymbolicPop.pop]
      rw [dite_eq_left hnext]
      exact h
    · rw [ite_eq_right hnext]
      simp only [TM2SymbolicPop.pop]
      rw [dite_eq_right hnext]
      by_cases hblank : none = candidate <;>
        simp [boolToken, hblank] <;> rfl
  · rw [program_other_run problem target k hk]
    simpa [TM2SymbolicPop.pop, hk] using
      (hcell ⟨k, candidate⟩ source slot)

end Undec.Core.Holant.Problem.VerifierCanonicalSymbolicPopPostfix
