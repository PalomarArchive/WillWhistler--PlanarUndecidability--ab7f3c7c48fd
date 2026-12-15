module

public import Undec.Core.Holant.Problem.CountingTM2TransitionRelationCircuit

/-!
# Public verifier transition relation

The one-circuit local row checker is specialized to the actual public
`CountingProblem` verifier. Its input consists of two rows, each with
`verifierBitPolynomial.eval |x|` bits. Its gate count is bounded by a
source-length polynomial derived from the physical stack-width bound.
For a fixed witness and time index, the next canonical row satisfies
the circuit and is the unique legal bounded row that does so.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open scoped Classical
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2TransitionRelationCircuit

/-- A real circuit on the concatenation of two public verifier rows. -/
noncomputable def CountingProblem.verifierTransitionCircuit
    (problem : CountingProblem) (input : List Bool) :=
  transitionCircuit problem.verifierMachine.tm
    (problem.verifierStackPolynomial.eval input.length)

/-- Source-length polynomial paying for all gates in one complete
adjacent-row relation circuit. -/
noncomputable def CountingProblem.verifierTransitionGatePolynomial
    (problem : CountingProblem) : Polynomial ℕ :=
  let tm := problem.verifierMachine.tm
  Polynomial.C 2 +
    Polynomial.C (bitFormulaBound tm + 1) *
      (Polynomial.C (bitBase tm) +
        problem.verifierStackPolynomial *
          Polynomial.C (bitPerCell tm))

@[simp]
theorem CountingProblem.verifierTransitionGatePolynomial_eval
    (problem : CountingProblem) (length : ℕ) :
    problem.verifierTransitionGatePolynomial.eval length =
      2 +
        (bitFormulaBound problem.verifierMachine.tm + 1) *
          (bitBase problem.verifierMachine.tm +
            problem.verifierStackPolynomial.eval length *
              bitPerCell problem.verifierMachine.tm) := by
  simp [CountingProblem.verifierTransitionGatePolynomial]

theorem CountingProblem.verifierTransitionCircuit_gateCount_le
    (problem : CountingProblem) (input : List Bool) :
    (problem.verifierTransitionCircuit input).1 ≤
      problem.verifierTransitionGatePolynomial.eval
        input.length := by
  simpa [CountingProblem.verifierTransitionCircuit,
    CountingProblem.verifierTransitionGatePolynomial_eval]
    using transitionCircuit_gateCount_le
      problem.verifierMachine.tm
      (problem.verifierStackPolynomial.eval input.length)

/-- On every adjacent pair of actual verifier rows, the local
transition circuit accepts the two public row-bit vectors. -/
theorem CountingProblem.verifierTransitionCircuit_correct
    (problem : CountingProblem) (input : List Bool)
    (witness : Fin (problem.witnessLength.eval input.length) → Bool)
    (index : Fin (problem.verifierTimePolynomial.eval input.length)) :
    (problem.verifierTransitionCircuit input).2.eval
      (Fin.append
        (problem.verifierRowBits input witness
          ⟨index.val, by omega⟩)
        (problem.verifierRowBits input witness
          ⟨index.val + 1, by omega⟩)) = true := by
  exact transitionCircuit_correct
    problem.verifierMachine.tm
    (problem.verifierStackPolynomial.eval input.length)
    (problem.verifierBoundedRow input witness
      ⟨index.val, by omega⟩)
    (problem.verifierBoundedRow input witness
      ⟨index.val + 1, by omega⟩)
    (problem.verifierBoundedRow_step input witness index)

/-- The canonical next row is the unique supported width-bounded row
satisfying the local circuit equation with the current canonical row. -/
theorem CountingProblem.eq_verifierNextRow_of_transitionCircuit
    (problem : CountingProblem) (input : List Bool)
    (witness : Fin (problem.witnessLength.eval input.length) → Bool)
    (index : Fin (problem.verifierTimePolynomial.eval input.length))
    (candidate : BoundedCfg problem.verifierMachine.tm
      (problem.verifierStackPolynomial.eval input.length))
    (hrelation :
      (problem.verifierTransitionCircuit input).2.eval
        (Fin.append
          (problem.verifierRowBits input witness
            ⟨index.val, by omega⟩)
          (bitVector problem.verifierMachine.tm
            (problem.verifierStackPolynomial.eval input.length)
            candidate)) = true) :
    candidate = problem.verifierBoundedRow input witness
      ⟨index.val + 1, by omega⟩ := by
  rw [CountingProblem.verifierTransitionCircuit,
    transitionCircuit,
    Undec.Core.Holant.Problem.BooleanExpression.closedCircuit_correct]
    at hrelation
  exact eq_next_of_transitionFormula
    problem.verifierMachine.tm
    (problem.verifierStackPolynomial.eval input.length)
    (problem.verifierBoundedRow input witness
      ⟨index.val, by omega⟩)
    (problem.verifierBoundedRow input witness
      ⟨index.val + 1, by omega⟩)
    candidate
    (problem.verifierBoundedRow_step input witness index)
    hrelation

end Undec.Core.Holant.Statement
