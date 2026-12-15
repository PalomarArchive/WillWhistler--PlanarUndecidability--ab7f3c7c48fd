module

public import Undec.Core.Holant.Problem.CountingTM2InitialRelationCircuit

/-!
# Public verifier initial-row relation

The initial-row circuit takes witness bits and one alleged verifier
row. On every legal witness it accepts the canonical row and uniquely
determines that row among supported width-bounded configurations. Its
gate count is bounded by a polynomial in the original source length.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open scoped Classical
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2InitialRelationCircuit

noncomputable def CountingProblem.verifierInitialCircuit
    (problem : CountingProblem) (input : List Bool) :=
  initialRelationCircuit problem.verifierMachine.tm
    problem.verifierMachine.inputAlphabet.invFun
    input (problem.witnessLength.eval input.length)
    (problem.verifierStackPolynomial.eval input.length)

/-- The canonical first row is exactly the Mathlib machine's actual
initial configuration on the paired public input and witness. -/
theorem CountingProblem.verifierBoundedRow_zero
    (problem : CountingProblem) (input : List Bool)
    (witness : Fin (problem.witnessLength.eval input.length) → Bool) :
    (problem.verifierBoundedRow input witness
      ⟨0, by omega⟩).val =
      Turing.initList problem.verifierMachine.tm
        ((encodeBitPair (input, List.ofFn witness)).map
          problem.verifierMachine.inputAlphabet.invFun) := by
  rfl

theorem CountingProblem.verifierInitialCircuit_correct
    (problem : CountingProblem) (input : List Bool)
    (witness : Fin (problem.witnessLength.eval input.length) → Bool) :
    (problem.verifierInitialCircuit input).2.eval
      (Fin.append witness
        (problem.verifierRowBits input witness
          ⟨0, by omega⟩)) = true := by
  exact initialRelationCircuit_correct
    problem.verifierMachine.tm
    problem.verifierMachine.inputAlphabet.invFun
    input (problem.witnessLength.eval input.length)
    (problem.verifierStackPolynomial.eval input.length)
    witness (problem.verifierBoundedRow input witness
      ⟨0, by omega⟩)
    (problem.verifierBoundedRow_zero input witness)

theorem CountingProblem.eq_verifierInitialRow_of_circuit
    (problem : CountingProblem) (input : List Bool)
    (witness : Fin (problem.witnessLength.eval input.length) → Bool)
    (candidate : BoundedCfg problem.verifierMachine.tm
      (problem.verifierStackPolynomial.eval input.length))
    (hrelation :
      (problem.verifierInitialCircuit input).2.eval
        (Fin.append witness
          (bitVector problem.verifierMachine.tm
            (problem.verifierStackPolynomial.eval input.length)
            candidate)) = true) :
    candidate = problem.verifierBoundedRow input witness
      ⟨0, by omega⟩ := by
  rw [CountingProblem.verifierInitialCircuit,
    initialRelationCircuit,
    Undec.Core.Holant.Problem.BooleanExpression.closedCircuit_correct]
    at hrelation
  exact eq_initial_of_relation
    problem.verifierMachine.tm
    problem.verifierMachine.inputAlphabet.invFun
    input (problem.witnessLength.eval input.length)
    (problem.verifierStackPolynomial.eval input.length)
    witness
    (problem.verifierBoundedRow input witness
      ⟨0, by omega⟩)
    candidate
    (problem.verifierBoundedRow_zero input witness)
    hrelation

noncomputable def CountingProblem.verifierInitialGatePolynomial
    (problem : CountingProblem) : Polynomial ℕ :=
  Polynomial.C 2 +
    Polynomial.C 33 * problem.verifierBitPolynomial

@[simp]
theorem CountingProblem.verifierInitialGatePolynomial_eval
    (problem : CountingProblem) (length : ℕ) :
    problem.verifierInitialGatePolynomial.eval length =
      2 + 33 * problem.verifierBitPolynomial.eval length := by
  simp [CountingProblem.verifierInitialGatePolynomial]

theorem CountingProblem.verifierInitialCircuit_gateCount_le
    (problem : CountingProblem) (input : List Bool) :
    (problem.verifierInitialCircuit input).1 ≤
      problem.verifierInitialGatePolynomial.eval input.length := by
  have h := initialRelationCircuit_gateCount_le
    problem.verifierMachine.tm
    problem.verifierMachine.inputAlphabet.invFun
    input (problem.witnessLength.eval input.length)
    (problem.verifierStackPolynomial.eval input.length)
  simpa [CountingProblem.verifierInitialCircuit,
    CountingProblem.verifierInitialGatePolynomial_eval,
    CountingProblem.verifierBitPolynomial_eval]
    using h

end Undec.Core.Holant.Statement
