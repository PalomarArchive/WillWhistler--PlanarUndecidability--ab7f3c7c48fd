module

public import Undec.Core.Holant.Problem.CountingVerifierCanonicalInitialRelationPostfix
public import Undec.Core.Holant.Problem.CountingVerifierCanonicalExplicitBitList
public import Undec.Core.Holant.Problem.CountingTM2InitialRelationCircuit

/-!
# Semantics of the direct canonical initial-row formula

The physical printer's explicit row order covers every tagged bit.
Consequently its conjunction has the same pointwise initial-row
meaning as the older semantic circuit, after replacing the arbitrary
wire enumeration by the canonical palette.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.VerifierCanonicalInitialRelationSemantics

open scoped Classical
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2CanonicalBitIndex
open Undec.Core.Holant.Problem.VerifierCanonicalInitialRelationPostfix
open Undec.Core.Holant.Problem.VerifierCanonicalExplicitBitList
open Undec.Core.Holant.Problem.BooleanExpression

theorem bitTerm_eval
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool)
    (bit : BitIndex problem.verifierMachine.tm
      (problem.verifierStackPolynomial.eval source.length))
    (witness : Fin (problem.witnessLength.eval source.length) → Bool)
    (row : Fin (palette.dimension
      (problem.verifierStackPolynomial.eval source.length)) → Bool) :
    (bitTerm problem palette source bit).eval
        (Fin.append witness row) =
      decide
        ((TM2InitialRowFormula.initialBitFormula
          problem.verifierMachine.tm
          problem.verifierMachine.inputAlphabet.invFun
          source
          (problem.witnessLength.eval source.length)
          (problem.verifierStackPolynomial.eval source.length)
          bit).eval witness =
          row (palette.wire _ bit)) := by
  rw [bitTerm, equal_eval, reindex_eval]
  have hleft :
      Fin.append witness row ∘
        Fin.castAdd
          (palette.dimension
            (problem.verifierStackPolynomial.eval source.length)) =
        witness := by
    funext index
    exact Fin.append_left witness row index
  rw [hleft]
  change decide (_ =
    Fin.append witness row
      (Fin.natAdd
        (problem.witnessLength.eval source.length)
        (palette.wire _ bit))) = _
  rw [Fin.append_right]

/-- The physical initial-row formula accepts precisely the
pointwise initial-row equations, for arbitrary raw row assignments. -/
theorem formula_eval_true_iff
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool)
    (witness : Fin (problem.witnessLength.eval source.length) → Bool)
    (row : Fin (palette.dimension
      (problem.verifierStackPolynomial.eval source.length)) → Bool) :
    (formula problem palette source).eval
        (Fin.append witness row) = true ↔
      ∀ bit : BitIndex problem.verifierMachine.tm
          (problem.verifierStackPolynomial.eval source.length),
        (TM2InitialRowFormula.initialBitFormula
          problem.verifierMachine.tm
          problem.verifierMachine.inputAlphabet.invFun
          source
          (problem.witnessLength.eval source.length)
          (problem.verifierStackPolynomial.eval source.length)
          bit).eval witness =
          row (palette.wire _ bit) := by
  rw [formula,
    VerifierCanonicalExplicitBitList.bigAnd_eval_true_iff]
  constructor
  · intro hall bit
    have hterm := hall bit
    rw [bitTerm_eval] at hterm
    exact of_decide_eq_true hterm
  · intro hall bit
    rw [bitTerm_eval]
    exact decide_eq_true (hall bit)

/-- A canonical row read at one tagged bit is the same old semantic
row after applying the proved coordinate permutation. -/
theorem toOld_wire
    (tm : Turing.FinTM2) (palette : Palette tm)
    (width : ℕ)
    (row : Fin (palette.dimension width) → Bool)
    (bit : BitIndex tm width) :
    palette.toOld width row
        (TM2FiniteControlCircuit.wire tm width bit) =
      row (palette.wire width bit) := by
  simp [Palette.toOld, Palette.oldToCanonical,
    Palette.wire, TM2FiniteControlCircuit.wire]

/-- An old input literal reindexes exactly to the corresponding
canonical input literal. -/
theorem reindex_input_wire
    (tm : Turing.FinTM2) (palette : Palette tm)
    (width : ℕ) (bit : BitIndex tm width) :
    (BooleanExpression.input
      (TM2FiniteControlCircuit.wire tm width bit)).reindex
        (palette.oldToCanonical width) =
      BooleanExpression.input (palette.wire width bit) := by
  have h := toOld_wire tm palette width
    (fun index => decide (index = palette.wire width bit)) bit
  have h' : decide
      (palette.oldToCanonical width
          (TM2FiniteControlCircuit.wire tm width bit) =
        palette.wire width bit) = true := by
    simpa [Palette.toOld] using h
  simpa [BooleanExpression.reindex] using
    congrArg BooleanExpression.input
      (of_decide_eq_true h')

/-- The direct canonical initial relation and the earlier semantic
initial relation are equivalent after the explicit row permutation. -/
theorem formula_iff_old
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool)
    (witness : Fin (problem.witnessLength.eval source.length) → Bool)
    (row : Fin (palette.dimension
      (problem.verifierStackPolynomial.eval source.length)) → Bool) :
    (formula problem palette source).eval
        (Fin.append witness row) = true ↔
      (TM2InitialRelationCircuit.initialRelationFormula
        problem.verifierMachine.tm
        problem.verifierMachine.inputAlphabet.invFun
        source
        (problem.witnessLength.eval source.length)
        (problem.verifierStackPolynomial.eval source.length)).eval
          (Fin.append witness
            (palette.toOld _ row)) = true := by
  rw [formula_eval_true_iff,
    TM2InitialRelationCircuit.initialRelationFormula_eval_true_iff]
  simp only [toOld_wire]

end Undec.Core.Holant.Problem.VerifierCanonicalInitialRelationSemantics
