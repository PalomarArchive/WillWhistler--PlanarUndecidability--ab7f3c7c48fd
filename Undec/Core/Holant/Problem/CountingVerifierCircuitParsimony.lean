module

public import Undec.Core.Holant.Problem.CountingTableauBitEquiv

/-!
# Parsimony of the whole-verifier circuit

Every accepted witness has one satisfying input assignment to the
complete circuit: its own bits followed by its unique canonical
tableau. The circuit has no satisfying input for a rejected witness.
The flat witness/tableau input equivalence makes this an actual
equivalence with `SequentialBooleanCircuit.AcceptingInputs`, hence an
exact equality with the public `CountingProblem.count`.

The circuit is a mathematical object with polynomial input and gate
bounds. A polynomial-time TM2 machine writing its canonical public
description is still a separate obligation.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open scoped Classical
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.TableauBitIndex
open Undec.Core.Holant.Problem.TM2TransitionRelationCircuit

/-- Decode a flat complete-circuit input into its witness and row
vectors, then invoke the checked unique-extension theorem. -/
private theorem CountingProblem.acceptingWholeCircuit_decoded
    (problem : CountingProblem) (input : List Bool)
    (assignment :
      (problem.verifierWholeTableauCircuit input).2.AcceptingInputs) :
    let witness := decodeWitness
      (problem.witnessLength.eval input.length)
      (problem.verifierTimePolynomial.eval input.length)
      (rowBits problem.verifierMachine.tm
        (problem.verifierStackPolynomial.eval input.length))
      assignment.val
    let rows := decodeRows
      (problem.witnessLength.eval input.length)
      (problem.verifierTimePolynomial.eval input.length)
      (rowBits problem.verifierMachine.tm
        (problem.verifierStackPolynomial.eval input.length))
      assignment.val
    rows = problem.verifierCanonicalBitRows input witness ∧
      problem.accepts input (List.ofFn witness) = true := by
  dsimp
  apply (problem.verifierWholeTableauCircuit_eval_iff input
    (decodeWitness
      (problem.witnessLength.eval input.length)
      (problem.verifierTimePolynomial.eval input.length)
      (rowBits problem.verifierMachine.tm
        (problem.verifierStackPolynomial.eval input.length))
      assignment.val)
    (decodeRows
      (problem.witnessLength.eval input.length)
      (problem.verifierTimePolynomial.eval input.length)
      (rowBits problem.verifierMachine.tm
        (problem.verifierStackPolynomial.eval input.length))
      assignment.val)).1
  rw [input_decode]
  exact assignment.property

/-- Explicit one-to-one correspondence between accepted public
witnesses and satisfying inputs of the real verifier circuit. -/
noncomputable def CountingProblem.acceptingWitnessEquivWholeCircuit
    (problem : CountingProblem) (input : List Bool) :
    problem.AcceptingVerifierWitnesses input ≃
      (problem.verifierWholeTableauCircuit input).2.AcceptingInputs where
  toFun := fun witness =>
    ⟨TableauBitIndex.input
      (problem.witnessLength.eval input.length)
      (problem.verifierTimePolynomial.eval input.length)
      (rowBits problem.verifierMachine.tm
        (problem.verifierStackPolynomial.eval input.length))
      witness.val
      (problem.verifierCanonicalBitRows input witness.val),
      (problem.verifierWholeTableauCircuit_eval_iff input
        witness.val
        (problem.verifierCanonicalBitRows input witness.val)).2
        ⟨rfl, witness.property⟩⟩
  invFun := fun assignment =>
    ⟨decodeWitness
      (problem.witnessLength.eval input.length)
      (problem.verifierTimePolynomial.eval input.length)
      (rowBits problem.verifierMachine.tm
        (problem.verifierStackPolynomial.eval input.length))
      assignment.val, by
      exact (problem.acceptingWholeCircuit_decoded input assignment).2⟩
  left_inv := by
    intro witness
    apply Subtype.ext
    exact decodeWitness_input
      (problem.witnessLength.eval input.length)
      (problem.verifierTimePolynomial.eval input.length)
      (rowBits problem.verifierMachine.tm
        (problem.verifierStackPolynomial.eval input.length))
      witness.val
      (problem.verifierCanonicalBitRows input witness.val)
  right_inv := by
    intro assignment
    apply Subtype.ext
    have hdecoded := problem.acceptingWholeCircuit_decoded
      input assignment
    change TableauBitIndex.input
        (problem.witnessLength.eval input.length)
        (problem.verifierTimePolynomial.eval input.length)
        (rowBits problem.verifierMachine.tm
          (problem.verifierStackPolynomial.eval input.length))
        (decodeWitness
          (problem.witnessLength.eval input.length)
          (problem.verifierTimePolynomial.eval input.length)
          (rowBits problem.verifierMachine.tm
            (problem.verifierStackPolynomial.eval input.length))
          assignment.val)
        (problem.verifierCanonicalBitRows input
          (decodeWitness
            (problem.witnessLength.eval input.length)
            (problem.verifierTimePolynomial.eval input.length)
            (rowBits problem.verifierMachine.tm
              (problem.verifierStackPolynomial.eval input.length))
            assignment.val)) = assignment.val
    rw [← hdecoded.1]
    exact input_decode
      (problem.witnessLength.eval input.length)
      (problem.verifierTimePolynomial.eval input.length)
      (rowBits problem.verifierMachine.tm
        (problem.verifierStackPolynomial.eval input.length))
      assignment.val

/-- The public #P count is exactly the number of satisfying external
inputs to the constructed sequential Boolean circuit. -/
theorem CountingProblem.count_eq_verifierCircuitAcceptingInputs
    (problem : CountingProblem) (input : List Bool) :
    problem.count input =
      Fintype.card
        (problem.verifierWholeTableauCircuit input).2.AcceptingInputs := by
  classical
  calc
    problem.count input =
        Fintype.card (problem.AcceptingVerifierWitnesses input) := by
      rw [CountingProblem.count, Fintype.card_subtype]
      simp only [Finset.sum_boole, Nat.cast_id]
    _ = Fintype.card
          (problem.verifierWholeTableauCircuit input).2.AcceptingInputs :=
      Fintype.card_congr
        (problem.acceptingWitnessEquivWholeCircuit input)

end Undec.Core.Holant.Statement
