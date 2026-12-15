module

public import Undec.Core.Holant.Problem.CountingTM2DeterministicTableau

/-!
# Parsimonious verifier tableaux for the public counting model

For each fixed-length witness, the actual TM2 verifier has exactly one
locally consistent tableau of the polynomially bounded run length. Its
last configuration is the official Boolean output configuration. Hence
adding tableau variables preserves the public `CountingProblem.count`.

This theorem is semantic. The construction of polynomial-size Boolean
circuits for the local row equations is a separate task.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open Undec.Core.Holant.Problem.TM2DeterministicTableau

/-- Initial physical TM2 configuration for a public input and one legal
fixed-length witness. -/
noncomputable def CountingProblem.verifierInitialConfiguration
    (problem : CountingProblem) (input : List Bool)
    (witness : Fin (problem.witnessLength.eval input.length) → Bool) :
    problem.verifierMachine.tm.Cfg :=
  Turing.initList problem.verifierMachine.tm
    ((encodeBitPair (input, List.ofFn witness)).map
      problem.verifierMachine.inputAlphabet.invFun)

/-- The canonical fixed-time sequence of verifier configurations. -/
noncomputable def CountingProblem.verifierRows
    (problem : CountingProblem) (input : List Bool)
    (witness : Fin (problem.witnessLength.eval input.length) → Bool) :
    Fin (problem.verifierTimePolynomial.eval input.length + 1) →
      problem.verifierMachine.tm.Cfg :=
  rows problem.verifierMachine.tm.step
    (problem.verifierInitialConfiguration input witness)
    (problem.verifierTimePolynomial.eval input.length)

/-- The official output configuration for a Boolean answer. -/
noncomputable def CountingProblem.verifierBooleanHalt
    (problem : CountingProblem) (answer : Bool) :
    problem.verifierMachine.tm.Cfg :=
  Turing.haltList problem.verifierMachine.tm
    ((encodeBool answer).map
      problem.verifierMachine.outputAlphabet.invFun)

/-- The last row is exactly the machine's claimed Boolean answer. -/
theorem CountingProblem.verifierRows_final
    (problem : CountingProblem) (input : List Bool)
    (witness : Fin (problem.witnessLength.eval input.length) → Bool) :
    problem.verifierRows input witness
      ⟨problem.verifierTimePolynomial.eval input.length, by omega⟩ =
      problem.verifierBooleanHalt
        (problem.accepts input (List.ofFn witness)) := by
  have hlength : (List.ofFn witness).length =
      problem.witnessLength.eval input.length := by simp
  exact tm2_final_row
    ((encodeBitPair (input, List.ofFn witness)).map
      problem.verifierMachine.inputAlphabet.invFun)
    ((encodeBool (problem.accepts input (List.ofFn witness))).map
      problem.verifierMachine.outputAlphabet.invFun)
    (problem.verifierTimePolynomial.eval input.length)
    (problem.verifierOutputsInTime input (List.ofFn witness) hlength)

/-- Distinct Boolean outputs give distinct official final machine
configurations. -/
theorem CountingProblem.verifierBooleanHalt_injective
    (problem : CountingProblem) :
    Function.Injective problem.verifierBooleanHalt := by
  intro first second heq
  have hwords := haltList_injective problem.verifierMachine.tm heq
  have hcodes := congrArg
    (fun word => word.map problem.verifierMachine.outputAlphabet)
    hwords
  have hcode : encodeBool first = encodeBool second := by
    simpa [List.map_map] using hcodes
  exact encodeBool_injective hcode

/-- A canonical tableau ends in the accepting output configuration
precisely when the source verifier accepts its witness. -/
theorem CountingProblem.verifierRows_accepts_iff
    (problem : CountingProblem) (input : List Bool)
    (witness : Fin (problem.witnessLength.eval input.length) → Bool) :
    problem.verifierRows input witness
      ⟨problem.verifierTimePolynomial.eval input.length, by omega⟩ =
        problem.verifierBooleanHalt true ↔
      problem.accepts input (List.ofFn witness) = true := by
  rw [problem.verifierRows_final input witness]
  exact problem.verifierBooleanHalt_injective.eq_iff

/-- The accepted witnesses counted by the public #P definition. -/
abbrev CountingProblem.AcceptingVerifierWitnesses
    (problem : CountingProblem) (input : List Bool) :=
  {witness : Fin (problem.witnessLength.eval input.length) → Bool //
    problem.accepts input (List.ofFn witness) = true}

/-- Accepted witnesses together with a locally consistent fixed-time
TM2 tableau. The final condition reads the actual Boolean output. -/
abbrev CountingProblem.AcceptingVerifierTableaux
    (problem : CountingProblem) (input : List Bool) :=
  {pair :
      (Fin (problem.witnessLength.eval input.length) → Bool) ×
        (Fin (problem.verifierTimePolynomial.eval input.length + 1) →
          problem.verifierMachine.tm.Cfg) //
    Consistent problem.verifierMachine.tm.step
      (problem.verifierInitialConfiguration input pair.1)
      (problem.verifierTimePolynomial.eval input.length) pair.2 ∧
    pair.2 ⟨problem.verifierTimePolynomial.eval input.length, by omega⟩ =
      problem.verifierBooleanHalt true}

/-- Each accepting public witness has a unique accepting physical
TM2 tableau, and every such tableau arises this way. -/
noncomputable def CountingProblem.acceptingWitnessEquivTableau
    (problem : CountingProblem) (input : List Bool) :
    problem.AcceptingVerifierWitnesses input ≃
      problem.AcceptingVerifierTableaux input where
  toFun := fun witness =>
    ⟨(witness.1, problem.verifierRows input witness.1),
      rows_consistent _ _ _,
      (problem.verifierRows_accepts_iff input witness.1).2 witness.2⟩
  invFun := fun tableau =>
    ⟨tableau.1.1, by
      have hrows := eq_rows_of_consistent
        problem.verifierMachine.tm.step
        (problem.verifierInitialConfiguration input tableau.1.1)
        (problem.verifierTimePolynomial.eval input.length)
        tableau.1.2 tableau.2.1
      have hfinal := tableau.2.2
      rw [hrows] at hfinal
      exact (problem.verifierRows_accepts_iff input tableau.1.1).1 hfinal⟩
  left_inv := by
    intro witness
    apply Subtype.ext
    rfl
  right_inv := by
    rintro ⟨⟨witness, tableau⟩, h⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact (eq_rows_of_consistent
        problem.verifierMachine.tm.step
        (problem.verifierInitialConfiguration input witness)
        (problem.verifierTimePolynomial.eval input.length)
        tableau h.1).symm

/-- A finite accepted-witness set supplies a finite accepted-tableau
set, even though Mathlib permits infinite declared internal alphabets. -/
@[instance_reducible]
noncomputable def CountingProblem.acceptingVerifierTableauxFintype
    (problem : CountingProblem) (input : List Bool) :
    Fintype (problem.AcceptingVerifierTableaux input) := by
  classical
  exact Fintype.ofEquiv
    (problem.AcceptingVerifierWitnesses input)
    (problem.acceptingWitnessEquivTableau input)

/-- Count preservation in the exact finite-sum form of the challenge's
public `CountingProblem.count`. -/
theorem CountingProblem.count_eq_card_acceptingVerifierTableaux
    (problem : CountingProblem) (input : List Bool) :
    problem.count input =
      @Fintype.card (problem.AcceptingVerifierTableaux input)
        (problem.acceptingVerifierTableauxFintype input) := by
  classical
  letI : Fintype (problem.AcceptingVerifierTableaux input) :=
    problem.acceptingVerifierTableauxFintype input
  calc
    problem.count input =
        Fintype.card (problem.AcceptingVerifierWitnesses input) := by
      rw [CountingProblem.count, Fintype.card_subtype]
      simp only [Finset.sum_boole, Nat.cast_id]
    _ = @Fintype.card (problem.AcceptingVerifierTableaux input)
          (problem.acceptingVerifierTableauxFintype input) := by
      exact Fintype.card_congr
        (problem.acceptingWitnessEquivTableau input)

end Undec.Core.Holant.Statement
