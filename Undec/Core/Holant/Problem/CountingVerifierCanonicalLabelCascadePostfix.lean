module

public import Undec.Core.Holant.Problem.CountingVerifierCanonicalTransitionSemantics
public import Undec.Core.Holant.Problem.CountingBooleanPostfixConditionalEquality

/-!
# Physical fixed-label cascade for canonical TM2 transitions

A fixed verifier has finitely many control labels. If one physical
source printer is supplied for each label's selected output-bit
formula, this construction prints their totalized conditional
cascade. Its only variable input is the public source word; all label
tests are fixed canonical wire tokens. This does not supply the
statement-body printers themselves.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.VerifierCanonicalLabelCascadePostfix

open scoped Classical
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Problem.TM2CanonicalBitIndex
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2BoundaryStepCircuit
open Undec.Core.Holant.Problem.TM2SymbolicMachineStep
open Undec.Core.Holant.Problem.BooleanExpression

local notation "N" => natBitEncoding
local notation "T" => prodBitEncoding N N
local notation "L" => listBitEncoding T
local notation "B" => bitstringEncoding

/-- One fixed canonical one-hot test for the current control label. -/
noncomputable def labelTest
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool)
    (label : problem.verifierMachine.tm.Λ) :
    BooleanExpression
      (palette.dimension
        (problem.verifierStackPolynomial.eval source.length)) :=
  .input (palette.wire _ (.inl (some label)))

/-- Its token stream is a construction-time constant. -/
noncomputable def labelProgram
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (label : problem.verifierMachine.tm.Λ) :
    Program (List Bool) (List (ℕ × ℕ)) B L :=
  constant B L [(2, (palette.label (some label)).val)]

@[simp] theorem labelProgram_tokens
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool)
    (label : problem.verifierMachine.tm.Λ) :
    (labelProgram problem palette label).run source =
      (labelTest problem palette source label).postfixTokens := by
  change [(2, (palette.label (some label)).val)] =
    [(2, (palette.wire _ (.inl (some label))).val)]
  rw [Palette.wire_label_val]

/-- The source-dependent type of one selected canonical step bit. -/
abbrev BranchFormula
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :=
  problem.verifierMachine.tm.Λ →
    (source : List Bool) →
      BooleanExpression
        (palette.dimension
          (problem.verifierStackPolynomial.eval source.length))

/-- Direct formula syntax for a finite fixed-label cascade. -/
noncomputable def formulaAux
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (branch : BranchFormula problem palette)
    (fallback : (source : List Bool) →
      BooleanExpression
        (palette.dimension
          (problem.verifierStackPolynomial.eval source.length))) :
    List problem.verifierMachine.tm.Λ →
      (source : List Bool) →
        BooleanExpression
          (palette.dimension
            (problem.verifierStackPolynomial.eval source.length))
  | [], source => fallback source
  | label :: rest, source =>
      BooleanExpression.cond
        (labelTest problem palette source label)
        (branch label source)
        (formulaAux problem palette branch fallback rest source)

/-- Physical cascade over the fixed label list. -/
noncomputable def programAux
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (branch : problem.verifierMachine.tm.Λ →
      Program (List Bool) (List (ℕ × ℕ)) B L)
    (fallback : Program (List Bool) (List (ℕ × ℕ)) B L) :
    List problem.verifierMachine.tm.Λ →
      Program (List Bool) (List (ℕ × ℕ)) B L
  | [] => fallback
  | label :: rest =>
      PostfixConditionalEquality.conditional.comp
        (((labelProgram problem palette label).fanout
          (branch label)).fanout
          (programAux problem palette branch fallback rest))

/-- Exact source-to-postfix correctness of the finite cascade,
assuming exact source printers for the selected statement bits. -/
theorem programAux_formulaAux
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (branchFormula : BranchFormula problem palette)
    (fallbackFormula : (source : List Bool) →
      BooleanExpression
        (palette.dimension
          (problem.verifierStackPolynomial.eval source.length)))
    (branch : problem.verifierMachine.tm.Λ →
      Program (List Bool) (List (ℕ × ℕ)) B L)
    (fallback : Program (List Bool) (List (ℕ × ℕ)) B L)
    (hbranch : ∀ label source,
      (branch label).run source =
        (branchFormula label source).postfixTokens)
    (hfallback : ∀ source,
      fallback.run source =
        (fallbackFormula source).postfixTokens)
    (labels : List problem.verifierMachine.tm.Λ)
    (source : List Bool) :
    (programAux problem palette branch fallback labels).run source =
      (formulaAux problem palette branchFormula
        fallbackFormula labels source).postfixTokens := by
  induction labels with
  | nil => exact hfallback source
  | cons label rest ih =>
      change PostfixConditionalEquality.conditional.run
        (((labelProgram problem palette label).run source,
          (branch label).run source),
          (programAux problem palette branch fallback rest).run
            source) = _
      rw [labelProgram_tokens, hbranch, ih]
      exact PostfixConditionalEquality.conditional_tokens _ _ _

private theorem reindex_cond
    {inputs outputs : ℕ}
    (wire : Fin inputs → Fin outputs)
    (test yes no : BooleanExpression inputs) :
    (BooleanExpression.cond test yes no).reindex wire =
      BooleanExpression.cond (test.reindex wire)
        (yes.reindex wire) (no.reindex wire) := by
  simp [BooleanExpression.cond, BooleanExpression.disj,
    BooleanExpression.reindex]

private theorem labelTest_reindex
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool)
    (label : problem.verifierMachine.tm.Λ) :
    (TM2TotalStepCircuit.labelTest
      problem.verifierMachine.tm
      (problem.verifierStackPolynomial.eval source.length)
      label).reindex
        (palette.oldToCanonical _) =
      labelTest problem palette source label := by
  simpa [TM2TotalStepCircuit.labelTest, labelTest] using
    (VerifierCanonicalInitialRelationSemantics.reindex_input_wire
      problem.verifierMachine.tm palette
      (problem.verifierStackPolynomial.eval source.length)
      (.inl (some label)))

/-- The physical cascade's target formula is exactly the transported
old total-step formula when its branches are the transported symbolic
statement bits. The needed branch printers remain separate data. -/
theorem formulaAux_totalStep
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (bitSelector : (source : List Bool) →
      BitIndex problem.verifierMachine.tm
        (problem.verifierStackPolynomial.eval source.length))
    (source : List Bool)
    (labels : List problem.verifierMachine.tm.Λ) :
    formulaAux problem palette
      (fun label source' =>
        ((stepAtLabel problem.verifierMachine.tm
          (problem.verifierStackPolynomial.eval source'.length)
          label)
          (liftBit problem.verifierMachine.tm
            (problem.verifierStackPolynomial.eval source'.length)
            (workingCapacity problem.verifierMachine.tm
              (problem.verifierStackPolynomial.eval source'.length))
            (width_le_workingCapacity _ _) (bitSelector source'))).reindex
              (palette.oldToCanonical _))
      (fun source' =>
        BooleanExpression.input
          (palette.wire _ (bitSelector source')))
      labels source =
    (TM2TotalStepCircuit.totalStepFormulaAux
      problem.verifierMachine.tm
      (problem.verifierStackPolynomial.eval source.length)
      (bitSelector source) labels).reindex
        (palette.oldToCanonical _) := by
  induction labels with
  | nil => simp [formulaAux,
      TM2TotalStepCircuit.totalStepFormulaAux,
      BooleanExpression.reindex,
      TM2FiniteControlCircuit.wire, Palette.oldToCanonical,
      Palette.wire]
  | cons label rest ih =>
      simp only [formulaAux,
        TM2TotalStepCircuit.totalStepFormulaAux]
      rw [reindex_cond, labelTest_reindex]
      exact congrArg₂ (BooleanExpression.cond
        (labelTest problem palette source label)) rfl ih

/-- Once a physical source printer supplies each fixed statement bit,
the label cascade physically prints the exact canonical total-step
formula for any source-paid bit selector. -/
theorem program_totalStep
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (bitSelector : (source : List Bool) →
      BitIndex problem.verifierMachine.tm
        (problem.verifierStackPolynomial.eval source.length))
    (branch : problem.verifierMachine.tm.Λ →
      Program (List Bool) (List (ℕ × ℕ)) B L)
    (fallback : Program (List Bool) (List (ℕ × ℕ)) B L)
    (hbranch : ∀ label source,
      (branch label).run source =
        (((stepAtLabel problem.verifierMachine.tm
          (problem.verifierStackPolynomial.eval source.length)
          label)
          (liftBit problem.verifierMachine.tm
            (problem.verifierStackPolynomial.eval source.length)
            (workingCapacity problem.verifierMachine.tm
              (problem.verifierStackPolynomial.eval source.length))
            (width_le_workingCapacity _ _) (bitSelector source))).reindex
              (palette.oldToCanonical _)).postfixTokens)
    (hfallback : ∀ source,
      fallback.run source =
        (BooleanExpression.input
          (palette.wire _ (bitSelector source))).postfixTokens)
    (source : List Bool) :
    (programAux problem palette branch fallback
      (TM2TotalStepCircuit.labelList
        problem.verifierMachine.tm)).run source =
      (VerifierCanonicalTransitionSemantics.stepBit
        problem.verifierMachine.tm palette
        (problem.verifierStackPolynomial.eval source.length)
        (bitSelector source)).postfixTokens := by
  rw [programAux_formulaAux problem palette
    (fun label source' =>
      ((stepAtLabel problem.verifierMachine.tm
        (problem.verifierStackPolynomial.eval source'.length)
        label)
        (liftBit problem.verifierMachine.tm
          (problem.verifierStackPolynomial.eval source'.length)
          (workingCapacity problem.verifierMachine.tm
            (problem.verifierStackPolynomial.eval source'.length))
          (width_le_workingCapacity _ _) (bitSelector source'))).reindex
            (palette.oldToCanonical _))
    (fun source' => BooleanExpression.input
      (palette.wire _ (bitSelector source')))
    branch fallback hbranch hfallback]
  rw [formulaAux_totalStep]
  rfl

end Undec.Core.Holant.Problem.VerifierCanonicalLabelCascadePostfix
