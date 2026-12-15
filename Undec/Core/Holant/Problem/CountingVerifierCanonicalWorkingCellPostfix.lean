module

public import Undec.Core.Holant.Problem.CountingVerifierCanonicalLabelCascadePostfix
public import Undec.Core.Holant.Problem.CountingTM2CanonicalCellWireProgram
public import Undec.Core.Holant.Problem.CountingSymbolicCellPostfixProgram
public import Undec.Core.Holant.Complexity.Structured.UnaryConversion
public import Undec.Core.Holant.Complexity.Structured.Conditional

/-!
# Physical public-row input in a wider symbolic working buffer

The fixed statement interpreter uses a temporary capacity larger than
the public tableau width. A physical program reads a source word and
binary working-buffer slot, then emits the canonical input literal
inside the public width and the fixed blank literal beyond it. The
width is computed from the source-paid unary polynomial evaluator.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.VerifierCanonicalWorkingCellPostfix

open scoped Classical
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2CanonicalBitIndex
open Undec.Core.Holant.Problem.TM2WorkingBufferInput
open Undec.Core.Holant.Problem.TM2SymbolicMachineStep
open Undec.Core.Holant.Problem.TM2CanonicalCellWireProgram
open Undec.Core.Holant.Problem.SymbolicCellPostfixProgram
open Undec.Core.Holant.Problem.BooleanExpression

local notation "N" => natBitEncoding
local notation "T" => prodBitEncoding N N
local notation "L" => listBitEncoding T
local notation "B" => bitstringEncoding
local notation "I" => prodBitEncoding B N

/-- Physical width test and one-hot public-input/blank selection for
one fixed stack-symbol category. -/
noncomputable def program
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (cell : CellKind problem.verifierMachine.tm) :
    Program (List Bool × ℕ) (List (ℕ × ℕ)) I L := by
  let source : Program _ _ I B := projectFirst B N
  let slot : Program _ _ I N := projectSecond B N
  let width : Program _ _ I N :=
    unaryToBinary.comp
      ((VerifierDimensionsProgram.sourcePolynomial
        problem.verifierStackPolynomial).comp source)
  let inside : Program _ _ I boolBitEncoding :=
    lessThan.comp (slot.fanout width)
  let publicInput : Program _ _ I L :=
    (TM2CanonicalCellWireProgram.inputToken
      problem.verifierMachine.tm palette cell).comp slot
  let blank : Program _ _ I L :=
    constant I L (boolToken (decide (none = cell.2)))
  exact (selectByBool L).comp
    (inside.fanout (publicInput.fanout blank))

@[simp] theorem program_run
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (cell : CellKind problem.verifierMachine.tm)
    (source : List Bool) (slot : ℕ) :
    (program problem palette cell).run (source, slot) =
      if slot < problem.verifierStackPolynomial.eval source.length then
        (TM2CanonicalCellWireProgram.inputToken
          problem.verifierMachine.tm palette cell).run slot
      else boolToken (decide (none = cell.2)) := by
  simp [program]

/-- At every valid temporary-buffer slot, this physical output is
exactly the old symbolic enlarged-cell input reindexed onto the
canonical public row. -/
theorem program_extendedStackBit
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (cell : CellKind problem.verifierMachine.tm)
    (source : List Bool)
    (slot : Fin (workingCapacity problem.verifierMachine.tm
      (problem.verifierStackPolynomial.eval source.length))) :
    (program problem palette cell).run (source, slot.val) =
      ((extendedStackBit problem.verifierMachine.tm
        (problem.verifierStackPolynomial.eval source.length)
        (workingCapacity problem.verifierMachine.tm
          (problem.verifierStackPolynomial.eval source.length))
        cell.1 slot cell.2).reindex
          (palette.oldToCanonical _)).postfixTokens := by
  rw [program_run]
  by_cases hslot : slot.val <
      problem.verifierStackPolynomial.eval source.length
  · simp only [ite_eq_left hslot, extendedStackBit, dite_eq_left hslot]
    rw [TM2CanonicalCellWireProgram.inputToken_eq_postfix
      problem.verifierMachine.tm palette
      (problem.verifierStackPolynomial.eval source.length)
      ⟨slot.val, hslot⟩ cell]
    have hinput :=
      VerifierCanonicalInitialRelationSemantics.reindex_input_wire
        problem.verifierMachine.tm palette
        (problem.verifierStackPolynomial.eval source.length)
        (.inr (.inr
          ⟨cell.1, ⟨slot.val, hslot⟩, cell.2⟩))
    exact congrArg BooleanExpression.postfixTokens hinput.symm
  · simp only [ite_eq_right hslot, extendedStackBit, dite_eq_right hslot]
    by_cases hblank : none = cell.2 <;>
      simp [boolToken, hblank,
        BooleanExpression.reindex,
        BooleanExpression.postfixTokens]

end Undec.Core.Holant.Problem.VerifierCanonicalWorkingCellPostfix
