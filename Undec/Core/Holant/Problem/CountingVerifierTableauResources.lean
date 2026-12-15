module

public import Undec.Core.Holant.Problem.CountingTM2StackBudget
public import Undec.Core.Holant.Statement.EncodingSize

/-!
# Polynomial resources of a statement-level counting verifier

Every `CountingProblem` supplies a concrete polynomial-time TM2 verifier.
Its input is the original word paired with one witness of the prescribed
length. The polynomials below bound that machine's physical input, run time,
and each stack, solely in the length of the original word. No tableau or
circuit compilation is asserted here.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open Undec.Core.Holant.Problem

/-- Select the machine witness already supplied by the public #P model. -/
noncomputable def CountingProblem.verifierMachine
    (problem : CountingProblem) :
    Turing.TM2ComputableInPolyTime encodeBitPair encodeBool
      (fun xy : List Bool × List Bool => problem.accepts xy.1 xy.2) :=
  problem.verifier.some

/-- Encoded length of a legal verifier input as a polynomial in source
length. The constant three accounts for the public pair delimiters. -/
noncomputable def CountingProblem.verifierInputPolynomial
    (problem : CountingProblem) : Polynomial ℕ :=
  3 + Polynomial.X + problem.witnessLength

@[simp]
theorem CountingProblem.verifierInputPolynomial_eval
    (problem : CountingProblem) (length : ℕ) :
    problem.verifierInputPolynomial.eval length =
      3 + length + problem.witnessLength.eval length := by
  simp [CountingProblem.verifierInputPolynomial]

theorem CountingProblem.verifierInput_length
    (problem : CountingProblem) (input witness : List Bool)
    (hwitness : witness.length =
      problem.witnessLength.eval input.length) :
    (encodeBitPair (input, witness)).length =
      problem.verifierInputPolynomial.eval input.length := by
  rw [encodeBitPair_length, hwitness,
    CountingProblem.verifierInputPolynomial_eval]

/-- Substitute the legal input length into the supplied machine's
polynomial time bound. -/
noncomputable def CountingProblem.verifierTimePolynomial
    (problem : CountingProblem) : Polynomial ℕ :=
  problem.verifierMachine.time.comp
    problem.verifierInputPolynomial

@[simp]
theorem CountingProblem.verifierTimePolynomial_eval
    (problem : CountingProblem) (length : ℕ) :
    problem.verifierTimePolynomial.eval length =
      problem.verifierMachine.time.eval
        (problem.verifierInputPolynomial.eval length) := by
  simp [CountingProblem.verifierTimePolynomial]

/-- The actual run-time bound, after the witness length is specialized
to the source word. -/
noncomputable def CountingProblem.verifierOutputsInTime
    (problem : CountingProblem) (input witness : List Bool)
    (hwitness : witness.length =
      problem.witnessLength.eval input.length) :
    Turing.TM2OutputsInTime problem.verifierMachine.tm
      ((encodeBitPair (input, witness)).map
        problem.verifierMachine.inputAlphabet.invFun)
      (some ((encodeBool (problem.accepts input witness)).map
        problem.verifierMachine.outputAlphabet.invFun))
      (problem.verifierTimePolynomial.eval input.length) := by
  simpa [CountingProblem.verifierTimePolynomial_eval,
    problem.verifierInput_length input witness hwitness] using
    (problem.verifierMachine.outputsFun (input, witness))

/-- A single source-length polynomial bounds the number of cells on
each physical stack, including the input stack. -/
noncomputable def CountingProblem.verifierStackPolynomial
    (problem : CountingProblem) : Polynomial ℕ :=
  problem.verifierInputPolynomial +
    problem.verifierTimePolynomial *
      Polynomial.C
        (TM2FiniteAlphabet.machinePushBudget
          problem.verifierMachine.tm)

@[simp]
theorem CountingProblem.verifierStackPolynomial_eval
    (problem : CountingProblem) (length : ℕ) :
    problem.verifierStackPolynomial.eval length =
      problem.verifierInputPolynomial.eval length +
        problem.verifierTimePolynomial.eval length *
          TM2FiniteAlphabet.machinePushBudget
            problem.verifierMachine.tm := by
  simp [CountingProblem.verifierStackPolynomial]

/-- The actual final configuration of every legal verifier computation
obeys the source-length polynomial stack bound. -/
theorem CountingProblem.verifierFinalStack_length_le
    (problem : CountingProblem) (input witness : List Bool)
    (hwitness : witness.length =
      problem.witnessLength.eval input.length)
    (k : problem.verifierMachine.tm.K) :
    ((Turing.haltList problem.verifierMachine.tm
      ((encodeBool (problem.accepts input witness)).map
        problem.verifierMachine.outputAlphabet.invFun)).stk k).length ≤
      problem.verifierStackPolynomial.eval input.length := by
  have hrun := problem.verifierOutputsInTime input witness hwitness
  have hbound := TM2FiniteAlphabet.evalsFromInput_stack_length_le
    problem.verifierMachine.tm
    ((encodeBitPair (input, witness)).map
      problem.verifierMachine.inputAlphabet.invFun)
    (Turing.haltList problem.verifierMachine.tm
      ((encodeBool (problem.accepts input witness)).map
        problem.verifierMachine.outputAlphabet.invFun))
    (problem.verifierTimePolynomial.eval input.length)
    hrun k
  rw [List.length_map,
    problem.verifierInput_length input witness hwitness] at hbound
  simpa [CountingProblem.verifierStackPolynomial_eval] using hbound

end Undec.Core.Holant.Statement
