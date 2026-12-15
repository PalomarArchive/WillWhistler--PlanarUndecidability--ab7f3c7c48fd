module

public import Undec.Core.Holant.Problem.CountingVerifierCanonicalSourcePacketCount
public import Undec.Core.Holant.Problem.CountingVerifierCanonicalInitialRelationSemantics
public import Undec.Core.Holant.Problem.CountingVerifierCanonicalFinalArbitraryRow
public import Undec.Core.Holant.Problem.CountingVerifierCanonicalTransitionSemantics

/-!
# Semantic comparison for the whole direct canonical tableau formula

The three direct canonical local relations are placed on the public
row-major flat wires. Their conjunction has the same truth value as
the old verifier tableau formula after the checked wire permutation
on every Boolean assignment, including malformed one-hot rows. No
printer for the transition relation is assumed here.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.VerifierCanonicalWholeFormulaSemantics

open scoped Classical
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem.TM2CanonicalBitIndex
open Undec.Core.Holant.Problem.TableauBitIndex
open Undec.Core.Holant.Problem.BooleanExpression

/-- Number of witness bits for the given source word. -/
noncomputable abbrev witnessLength
    (problem : CountingProblem) (source : List Bool) : ℕ :=
  problem.witnessLength.eval source.length

/-- Number of verifier steps in the tableau for the given source word. -/
noncomputable abbrev time
    (problem : CountingProblem) (source : List Bool) : ℕ :=
  problem.verifierTimePolynomial.eval source.length

/-- Stack width of the verifier tableau for the given source word. -/
noncomputable abbrev width
    (problem : CountingProblem) (source : List Bool) : ℕ :=
  problem.verifierStackPolynomial.eval source.length

/-- Number of canonical bits in each row of the verifier tableau. -/
noncomputable abbrev rowBits
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) : ℕ :=
  palette.dimension (width problem source)

/-- Direct initial relation placed on witness bits and row zero. -/
noncomputable def initialTerm
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    BooleanExpression
      (witnessLength problem source +
        (time problem source + 1) * rowBits problem palette source) :=
  (VerifierCanonicalInitialRelationPostfix.formula
    problem palette source).reindex
      (initialMap (witnessLength problem source)
        (time problem source) (rowBits problem palette source))

/-- Direct canonical adjacent-row relation at a valid time index. -/
noncomputable def transitionTerm
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool)
    (step : Fin (time problem source)) :
    BooleanExpression
      (witnessLength problem source +
        (time problem source + 1) * rowBits problem palette source) :=
  (VerifierCanonicalTransitionSemantics.formula
    problem.verifierMachine.tm palette (width problem source)).reindex
      (transitionMap (witnessLength problem source)
        (time problem source) (rowBits problem palette source) step)

/-- A total natural-index client for a physical time-range mapper.
Outside the source-paid range its value is irrelevant. -/
noncomputable def transitionAt
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) (step : ℕ) :
    BooleanExpression
      (witnessLength problem source +
        (time problem source + 1) * rowBits problem palette source) :=
  if h : step < time problem source then
    transitionTerm problem palette source ⟨step, h⟩
  else .trueExpr

/-- Direct fixed accepting target placed on the final row. -/
noncomputable def finalTerm
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    BooleanExpression
      (witnessLength problem source +
        (time problem source + 1) * rowBits problem palette source) :=
  (VerifierCanonicalFinalRelationPostfix.formula
    problem palette source).reindex
      (finalMap (witnessLength problem source)
        (time problem source) (rowBits problem palette source))

/-- The source packet host's canonical expression, with the direct
physical initial and final formulas and the semantic transition
target at each time index. -/
noncomputable def formula
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    BooleanExpression
      (witnessLength problem source +
        (time problem source + 1) * rowBits problem palette source) :=
  VerifierCanonicalSourcePacketHost.assembledExpression
    problem palette source
    (initialTerm problem palette source)
    (finalTerm problem palette source)
    (transitionAt problem palette source)

/-- The direct canonical expression and the old whole-tableau
verifier circuit have identical truth values on every flat Boolean
assignment under the exact canonical-row permutation. -/
theorem formula_eval_eq_verifierCircuit
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool)
    (assignment : Fin
      (witnessLength problem source +
        (time problem source + 1) * rowBits problem palette source) →
          Bool) :
    (formula problem palette source).eval assignment =
      (problem.verifierWholeTableauCircuit source).2.eval
        ((palette.flatEquiv
          (witnessLength problem source)
          (time problem source)
          (width problem source)).symm assignment) := by
  let witness := decodeWitness
    (witnessLength problem source) (time problem source)
    (rowBits problem palette source) assignment
  let rows := decodeRows
    (witnessLength problem source) (time problem source)
    (rowBits problem palette source) assignment
  have hassignment :
      input (witnessLength problem source) (time problem source)
        (rowBits problem palette source) witness rows = assignment :=
    input_decode _ _ _ assignment
  rw [← hassignment]
  have hinit :
      (initialTerm problem palette source).eval
          (input (witnessLength problem source) (time problem source)
            (rowBits problem palette source) witness rows) = true ↔
        (TM2InitialRelationCircuit.initialRelationFormula
          problem.verifierMachine.tm
          problem.verifierMachine.inputAlphabet.invFun source
          (witnessLength problem source) (width problem source)).eval
            (Fin.append witness
              (palette.toOld (width problem source)
                (rows ⟨0, by omega⟩))) = true := by
    rw [initialTerm, reindex_eval, input_initialMap]
    exact VerifierCanonicalInitialRelationSemantics.formula_iff_old
      problem palette source witness (rows ⟨0, by omega⟩)
  have hfinal :
      (finalTerm problem palette source).eval
          (input (witnessLength problem source) (time problem source)
            (rowBits problem palette source) witness rows) = true ↔
        (TM2TargetRowCircuit.targetFormula
          problem.verifierMachine.tm (width problem source)
          (problem.verifierBooleanHalt true)).eval
            (palette.toOld (width problem source)
              (rows ⟨time problem source, by omega⟩)) = true := by
    rw [finalTerm, reindex_eval, input_finalMap]
    exact Bool.eq_iff_iff.mp
      (VerifierCanonicalFinalArbitraryRow.formula_eval_eq_old
        problem palette source (rows ⟨time problem source, by omega⟩))
  have htransition (step : Fin (time problem source)) :
      (transitionAt problem palette source step.val).eval
          (input (witnessLength problem source) (time problem source)
            (rowBits problem palette source) witness rows) = true ↔
        (TM2TransitionRelationCircuit.transitionFormula
          problem.verifierMachine.tm (width problem source)).eval
            (Fin.append
              (palette.toOld (width problem source)
                (rows ⟨step.val, by omega⟩))
              (palette.toOld (width problem source)
                (rows ⟨step.val + 1, by omega⟩))) = true := by
    rw [transitionAt, dite_eq_left step.isLt,
      transitionTerm, reindex_eval, input_transitionMap]
    exact VerifierCanonicalTransitionSemantics.formula_iff_old
      problem.verifierMachine.tm palette (width problem source)
      (rows ⟨step.val, by omega⟩)
      (rows ⟨step.val + 1, by omega⟩)
  have hbig :
      (BooleanExpression.bigAnd
        ((List.range (time problem source)).map
          (transitionAt problem palette source))).eval
          (input (witnessLength problem source) (time problem source)
            (rowBits problem palette source) witness rows) = true ↔
        ∀ step : Fin (time problem source),
          (TM2TransitionRelationCircuit.transitionFormula
            problem.verifierMachine.tm (width problem source)).eval
              (Fin.append
                (palette.toOld (width problem source)
                  (rows ⟨step.val, by omega⟩))
                (palette.toOld (width problem source)
                  (rows ⟨step.val + 1, by omega⟩))) = true := by
    rw [BooleanExpression.bigAnd_eval_true_iff]
    constructor
    · intro hall step
      have hterm := hall
        (transitionAt problem palette source step.val)
        (List.mem_map.mpr
          ⟨step.val, List.mem_range.mpr step.isLt, rfl⟩)
      exact (htransition step).mp hterm
    · intro hall term hterm
      obtain ⟨step, hstep, rfl⟩ := List.mem_map.mp hterm
      exact (htransition ⟨step, List.mem_range.mp hstep⟩).mpr
        (hall ⟨step, List.mem_range.mp hstep⟩)
  have hcanonical :
      (formula problem palette source).eval
          (input (witnessLength problem source) (time problem source)
            (rowBits problem palette source) witness rows) = true ↔
        (TM2InitialRelationCircuit.initialRelationFormula
          problem.verifierMachine.tm
          problem.verifierMachine.inputAlphabet.invFun source
          (witnessLength problem source) (width problem source)).eval
            (Fin.append witness
              (palette.toOld (width problem source)
                (rows ⟨0, by omega⟩))) = true ∧
        (∀ step : Fin (time problem source),
          (TM2TransitionRelationCircuit.transitionFormula
            problem.verifierMachine.tm (width problem source)).eval
              (Fin.append
                (palette.toOld (width problem source)
                  (rows ⟨step.val, by omega⟩))
                (palette.toOld (width problem source)
                  (rows ⟨step.val + 1, by omega⟩))) = true) ∧
        (TM2TargetRowCircuit.targetFormula
          problem.verifierMachine.tm (width problem source)
          (problem.verifierBooleanHalt true)).eval
            (palette.toOld (width problem source)
              (rows ⟨time problem source, by omega⟩)) = true := by
    unfold formula VerifierCanonicalSourcePacketHost.assembledExpression
    simp only [BooleanExpression.eval, Bool.and_eq_true_iff]
    rw [hinit, hbig, hfinal]
  have hright :
      (problem.verifierWholeTableauCircuit source).2.eval
        ((palette.flatEquiv
          (witnessLength problem source)
          (time problem source)
          (width problem source)).symm
            (input (witnessLength problem source) (time problem source)
              (rowBits problem palette source) witness rows)) =
        (TM2WholeTableauFormula.formula
          problem.verifierMachine.tm
          problem.verifierMachine.inputAlphabet.invFun source
          (witnessLength problem source)
          (time problem source) (width problem source)
          (problem.verifierBooleanHalt true)).eval
            (input (witnessLength problem source)
              (time problem source)
              (TM2TransitionRelationCircuit.rowBits
                problem.verifierMachine.tm (width problem source))
              witness
              ((palette.rowsEquiv (width problem source)
                (time problem source)).symm rows)) := by
    rw [CountingProblem.verifierWholeTableauCircuit,
      TM2WholeTableauSize.circuit,
      BooleanExpression.closedCircuit_correct]
    change palette.transportEval
      (witnessLength problem source) (time problem source)
      (width problem source)
      (TM2WholeTableauFormula.formula
        problem.verifierMachine.tm
        problem.verifierMachine.inputAlphabet.invFun source
        (witnessLength problem source)
        (time problem source) (width problem source)
        (problem.verifierBooleanHalt true))
      (input (witnessLength problem source) (time problem source)
        (rowBits problem palette source) witness rows) = _
    exact palette.transportEval_input _ _ _ _ witness rows
  rw [hright]
  apply Bool.eq_iff_iff.mpr
  rw [hcanonical]
  rw [TM2WholeTableauFormula.formula_eval_true_iff]
  rfl

end Undec.Core.Holant.Problem.VerifierCanonicalWholeFormulaSemantics
