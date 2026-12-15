module

public import Undec.Core.Holant.Problem.CountingTM2TargetRowCircuit

/-!
# Exact accepting-final-row circuit for the public counting verifier

The circuit reads the canonical final verifier row and accepts exactly
the witnesses accepted by the verifier's official Boolean output.
The target-row checker handles an unreachable accepting halt row by
returning false, so no extra reachability hypothesis is required. Its
gate count is paid by the already derived source-length row polynomial.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open scoped Classical
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2TargetRowCircuit

noncomputable def CountingProblem.verifierAcceptingFinalCircuit
    (problem : CountingProblem) (input : List Bool) :=
  targetCircuit problem.verifierMachine.tm
    (problem.verifierStackPolynomial.eval input.length)
    (problem.verifierBooleanHalt true)

theorem CountingProblem.verifierAcceptingFinalCircuit_correct
    (problem : CountingProblem) (input : List Bool)
    (witness : Fin (problem.witnessLength.eval input.length) → Bool) :
    (problem.verifierAcceptingFinalCircuit input).2.eval
      (problem.verifierRowBits input witness
        ⟨problem.verifierTimePolynomial.eval input.length,
          by omega⟩) = true ↔
      problem.accepts input (List.ofFn witness) = true := by
  change
    (targetCircuit problem.verifierMachine.tm
      (problem.verifierStackPolynomial.eval input.length)
      (problem.verifierBooleanHalt true)).2.eval
        (bitVector problem.verifierMachine.tm
          (problem.verifierStackPolynomial.eval input.length)
          (problem.verifierBoundedRow input witness
            ⟨problem.verifierTimePolynomial.eval input.length,
              by omega⟩)) = true ↔ _
  rw [targetCircuit_correct]
  exact problem.verifierRows_accepts_iff input witness

noncomputable def CountingProblem.verifierFinalGatePolynomial
    (problem : CountingProblem) : Polynomial ℕ :=
  Polynomial.C 2 +
    Polynomial.C 3 * problem.verifierBitPolynomial

@[simp]
theorem CountingProblem.verifierFinalGatePolynomial_eval
    (problem : CountingProblem) (length : ℕ) :
    problem.verifierFinalGatePolynomial.eval length =
      2 + 3 * problem.verifierBitPolynomial.eval length := by
  simp [CountingProblem.verifierFinalGatePolynomial]

theorem CountingProblem.verifierAcceptingFinalCircuit_gateCount_le
    (problem : CountingProblem) (input : List Bool) :
    (problem.verifierAcceptingFinalCircuit input).1 ≤
      problem.verifierFinalGatePolynomial.eval input.length := by
  have h := targetCircuit_gateCount_le
    problem.verifierMachine.tm
    (problem.verifierStackPolynomial.eval input.length)
    (problem.verifierBooleanHalt true)
  simpa [CountingProblem.verifierAcceptingFinalCircuit,
    CountingProblem.verifierFinalGatePolynomial_eval,
    CountingProblem.verifierBitPolynomial_eval]
    using h

end Undec.Core.Holant.Statement
