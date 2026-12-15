module

public import Undec.Core.Holant.Problem.CountingTM2WholeTableauCorrectness

/-!
# One parsimonious verifier tableau circuit

For each source input, this is a single sequential Boolean circuit on
witness bits and all raw tableau-row bits. It accepts exactly when the
rows are the canonical deterministic verifier run for the witness and
that witness is accepted. Its gate count and input arity are bounded
by explicit polynomials in the original source length. No claim of a
polynomial-time machine writing the circuit description is made here.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open scoped Classical
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2TransitionRelationCircuit
open Undec.Core.Holant.Problem.TM2WholeTableauSize
open Undec.Core.Holant.Problem.TM2WholeTableauCorrectness
open Undec.Core.Holant.Problem.TableauBitIndex

noncomputable def CountingProblem.verifierWholeTableauCircuit
    (problem : CountingProblem) (input : List Bool) :=
  circuit problem.verifierMachine.tm
    problem.verifierMachine.inputAlphabet.invFun
    input (problem.witnessLength.eval input.length)
    (problem.verifierTimePolynomial.eval input.length)
    (problem.verifierStackPolynomial.eval input.length)
    (problem.verifierBooleanHalt true)

/-- The actual canonical row-bit array for one witness. -/
noncomputable def CountingProblem.verifierCanonicalBitRows
    (problem : CountingProblem) (input : List Bool)
    (witness : Fin (problem.witnessLength.eval input.length) → Bool) :
    Fin (problem.verifierTimePolynomial.eval input.length + 1) →
      Fin (rowBits problem.verifierMachine.tm
        (problem.verifierStackPolynomial.eval input.length)) →
        Bool :=
  fun index => problem.verifierRowBits input witness index

/-- The complete circuit accepts exactly one raw bit tableau per
accepted witness and none per rejected witness. -/
theorem CountingProblem.verifierWholeTableauCircuit_eval_iff
    (problem : CountingProblem) (input : List Bool)
    (witness : Fin (problem.witnessLength.eval input.length) → Bool)
    (rows :
      Fin (problem.verifierTimePolynomial.eval input.length + 1) →
        Fin (rowBits problem.verifierMachine.tm
          (problem.verifierStackPolynomial.eval input.length)) →
            Bool) :
    (problem.verifierWholeTableauCircuit input).2.eval
      (Undec.Core.Holant.Problem.TableauBitIndex.input
        (problem.witnessLength.eval input.length)
        (problem.verifierTimePolynomial.eval input.length)
        (rowBits problem.verifierMachine.tm
          (problem.verifierStackPolynomial.eval input.length))
        witness rows) = true ↔
      rows = problem.verifierCanonicalBitRows input witness ∧
        problem.accepts input (List.ofFn witness) = true := by
  rw [CountingProblem.verifierWholeTableauCircuit,
    circuit,
    Undec.Core.Holant.Problem.BooleanExpression.closedCircuit_correct]
  have hgeneric := formula_eval_iff_canonical_and_target
    problem.verifierMachine.tm
    problem.verifierMachine.inputAlphabet.invFun
    input (problem.witnessLength.eval input.length)
    (problem.verifierTimePolynomial.eval input.length)
    (problem.verifierStackPolynomial.eval input.length)
    (problem.verifierBooleanHalt true)
    witness (fun index =>
      problem.verifierBoundedRow input witness index)
    (problem.verifierBoundedRow_zero input witness)
    (problem.verifierBoundedRow_step input witness)
    rows
  rw [hgeneric]
  change (rows = problem.verifierCanonicalBitRows input witness ∧
      (problem.verifierBoundedRow input witness
        ⟨problem.verifierTimePolynomial.eval input.length,
          by omega⟩).val =
          problem.verifierBooleanHalt true) ↔
    (rows = problem.verifierCanonicalBitRows input witness ∧
      problem.accepts input (List.ofFn witness) = true)
  constructor
  · rintro ⟨hrows, hfinal⟩
    refine ⟨hrows, ?_⟩
    exact (problem.verifierRows_accepts_iff input witness).1
      hfinal
  · rintro ⟨hrows, haccept⟩
    refine ⟨hrows, ?_⟩
    exact (problem.verifierRows_accepts_iff input witness).2
      haccept

/-- Public source-length polynomial for the entire circuit input
arity: witness bits plus all finite one-hot tableau rows. -/
noncomputable def CountingProblem.verifierWholeInputPolynomial
    (problem : CountingProblem) : Polynomial ℕ :=
  problem.witnessLength +
    (problem.verifierTimePolynomial + 1) *
      problem.verifierBitPolynomial

@[simp]
theorem CountingProblem.verifierWholeInputPolynomial_eval
    (problem : CountingProblem) (length : ℕ) :
    problem.verifierWholeInputPolynomial.eval length =
      problem.witnessLength.eval length +
        (problem.verifierTimePolynomial.eval length + 1) *
          problem.verifierBitPolynomial.eval length := by
  simp [CountingProblem.verifierWholeInputPolynomial]

/-- The circuit input arity is exactly the stated source polynomial. -/
theorem CountingProblem.verifierWholeInput_card
    (problem : CountingProblem) (input : List Bool) :
    problem.witnessLength.eval input.length +
      (problem.verifierTimePolynomial.eval input.length + 1) *
        rowBits problem.verifierMachine.tm
          (problem.verifierStackPolynomial.eval input.length) =
      problem.verifierWholeInputPolynomial.eval input.length := by
  rw [CountingProblem.verifierWholeInputPolynomial_eval]
  change problem.witnessLength.eval input.length +
      (problem.verifierTimePolynomial.eval input.length + 1) *
        (@Fintype.card (BitIndex problem.verifierMachine.tm
          (problem.verifierStackPolynomial.eval input.length))
          (bitIndexFintype problem.verifierMachine.tm
            (problem.verifierStackPolynomial.eval input.length))) = _
  rw [problem.verifierBitIndex_card input]

/-- Public source-length polynomial paying for all gates in the
complete actual sequential circuit. -/
noncomputable def CountingProblem.verifierWholeGatePolynomial
    (problem : CountingProblem) : Polynomial ℕ :=
  let tm := problem.verifierMachine.tm
  Polynomial.C 6 +
    Polynomial.C 36 * problem.verifierBitPolynomial +
    problem.verifierTimePolynomial *
      (Polynomial.C 1 +
        Polynomial.C (bitFormulaBound tm + 1) *
          problem.verifierBitPolynomial) +
    problem.verifierTimePolynomial

@[simp]
theorem CountingProblem.verifierWholeGatePolynomial_eval
    (problem : CountingProblem) (length : ℕ) :
    problem.verifierWholeGatePolynomial.eval length =
      6 + 36 * problem.verifierBitPolynomial.eval length +
        problem.verifierTimePolynomial.eval length *
          (1 + (bitFormulaBound problem.verifierMachine.tm + 1) *
            problem.verifierBitPolynomial.eval length) +
        problem.verifierTimePolynomial.eval length := by
  simp [CountingProblem.verifierWholeGatePolynomial]

theorem CountingProblem.verifierWholeTableauCircuit_gateCount_le
    (problem : CountingProblem) (input : List Bool) :
    (problem.verifierWholeTableauCircuit input).1 ≤
      problem.verifierWholeGatePolynomial.eval input.length := by
  have h := circuit_gateCount_le
    problem.verifierMachine.tm
    problem.verifierMachine.inputAlphabet.invFun
    input (problem.witnessLength.eval input.length)
    (problem.verifierTimePolynomial.eval input.length)
    (problem.verifierStackPolynomial.eval input.length)
    (problem.verifierBooleanHalt true)
  simpa [CountingProblem.verifierWholeTableauCircuit,
    gateBound,
    CountingProblem.verifierWholeGatePolynomial_eval,
    CountingProblem.verifierBitPolynomial_eval]
    using h

end Undec.Core.Holant.Statement
