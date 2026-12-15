module

public import Mathlib

/-!
# Sequential Boolean circuits for counting reductions

Each gate may reference only earlier gates. This typed acyclicity makes
the full wire assignment unique for every input, the exact counting
property needed before a parsimonious circuit-to-CNF translation.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open scoped Classical

/-- One Boolean gate at position `i`. All gate references are strictly
earlier than `i`; input references use the fixed external input width. -/
inductive SequentialBooleanGate (inputs i : ℕ) where
  | falseGate : SequentialBooleanGate inputs i
  | trueGate : SequentialBooleanGate inputs i
  | input : Fin inputs → SequentialBooleanGate inputs i
  | neg : Fin i → SequentialBooleanGate inputs i
  | conj : Fin i → Fin i → SequentialBooleanGate inputs i
  deriving DecidableEq

namespace SequentialBooleanGate

/-- Evaluate one gate from its external inputs and prior gate values. -/
def eval {inputs i : ℕ} (gate : SequentialBooleanGate inputs i)
    (input : Fin inputs → Bool) (prior : Fin i → Bool) : Bool :=
  match gate with
  | .falseGate => false
  | .trueGate => true
  | .input index => input index
  | .neg index => !prior index
  | .conj first second => prior first && prior second

end SequentialBooleanGate

/-- A finite acyclic circuit with one designated output gate. -/
structure SequentialBooleanCircuit (inputs gates : ℕ) where
  gate : (index : Fin gates) → SequentialBooleanGate inputs index.val
  output : Fin gates

namespace SequentialBooleanCircuit

variable {inputs gates : ℕ}

/-- The value of one gate, recursively reading only earlier gates. -/
def evalAt (circuit : SequentialBooleanCircuit inputs gates)
    (input : Fin inputs → Bool) (index : Fin gates) : Bool :=
  (circuit.gate index).eval input (fun earlier =>
    circuit.evalAt input ⟨earlier.val, Nat.lt_trans earlier.isLt index.isLt⟩)
termination_by index.val
decreasing_by omega

/-- The circuit's designated Boolean output. -/
def eval (circuit : SequentialBooleanCircuit inputs gates)
    (input : Fin inputs → Bool) : Bool :=
  circuit.evalAt input circuit.output

/-- A total gate-value word satisfies each local gate equation. -/
def Consistent (circuit : SequentialBooleanCircuit inputs gates)
    (input : Fin inputs → Bool) (values : Fin gates → Bool) : Prop :=
  ∀ index, values index =
    (circuit.gate index).eval input (fun earlier =>
      values ⟨earlier.val, Nat.lt_trans earlier.isLt index.isLt⟩)

/-- Recursive evaluation produces a locally consistent gate word. -/
theorem evalAt_consistent (circuit : SequentialBooleanCircuit inputs gates)
    (input : Fin inputs → Bool) :
    circuit.Consistent input (circuit.evalAt input) := by
  intro index
  rw [evalAt]

/-- Every locally consistent gate word is the recursively evaluated
word. Thus auxiliary gate variables introduce no multiplicity. -/
theorem eq_evalAt_of_consistent
    (circuit : SequentialBooleanCircuit inputs gates)
    (input : Fin inputs → Bool) (values : Fin gates → Bool)
    (hconsistent : circuit.Consistent input values) :
    values = circuit.evalAt input := by
  funext index
  have hvalue (k : ℕ) : ∀ i : Fin gates, i.val = k →
      values i = circuit.evalAt input i := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro i hi
        have hprior (earlier : Fin i.val) :
            values ⟨earlier.val,
              Nat.lt_trans earlier.isLt i.isLt⟩ =
            circuit.evalAt input ⟨earlier.val,
              Nat.lt_trans earlier.isLt i.isLt⟩ := by
          exact ih earlier.val (by omega) _ rfl
        calc
          values i = (circuit.gate i).eval input (fun earlier =>
              values ⟨earlier.val,
                Nat.lt_trans earlier.isLt i.isLt⟩) :=
            hconsistent i
          _ = (circuit.gate i).eval input (fun earlier =>
              circuit.evalAt input ⟨earlier.val,
                Nat.lt_trans earlier.isLt i.isLt⟩) := by
            congr 1
            funext earlier
            exact hprior earlier
          _ = circuit.evalAt input i := by rw [evalAt]
  exact hvalue index.val index rfl

/-- The semantic gate word is the unique satisfying extension of an
external input. -/
theorem consistent_iff_eq_evalAt
    (circuit : SequentialBooleanCircuit inputs gates)
    (input : Fin inputs → Bool) (values : Fin gates → Bool) :
    circuit.Consistent input values ↔
      values = circuit.evalAt input := by
  constructor
  · exact circuit.eq_evalAt_of_consistent input values
  · intro h
    subst values
    exact circuit.evalAt_consistent input

/-- Accepting external input assignments. -/
abbrev AcceptingInputs (circuit : SequentialBooleanCircuit inputs gates) :=
  {input : Fin inputs → Bool // circuit.eval input = true}

/-- Accepting assignments of both external inputs and all auxiliary
gate wires, subject to every local gate equation. -/
abbrev AcceptingExtensions
    (circuit : SequentialBooleanCircuit inputs gates) :=
  {assignment : (Fin inputs → Bool) × (Fin gates → Bool) //
    circuit.Consistent assignment.1 assignment.2 ∧
      assignment.2 circuit.output = true}

/-- A satisfying external input has exactly one satisfying extension
through all auxiliary gate variables. -/
def acceptingInputEquivExtension
    (circuit : SequentialBooleanCircuit inputs gates) :
    circuit.AcceptingInputs ≃ circuit.AcceptingExtensions where
  toFun := fun input =>
    ⟨(input.1, circuit.evalAt input.1),
      circuit.evalAt_consistent input.1, input.2⟩
  invFun := fun assignment =>
    ⟨assignment.1.1, by
      have hvalues := circuit.eq_evalAt_of_consistent
        assignment.1.1 assignment.1.2 assignment.2.1
      have houtput := assignment.2.2
      rw [hvalues] at houtput
      exact houtput⟩
  left_inv := by
    intro input
    apply Subtype.ext
    rfl
  right_inv := by
    rintro ⟨⟨input, values⟩, h⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact (circuit.eq_evalAt_of_consistent input values h.1).symm

/-- Parsimony of the local gate-equation encoding: adding a Boolean
variable for each gate leaves the accepting count unchanged. -/
theorem card_acceptingInputs_eq_extensions
    (circuit : SequentialBooleanCircuit inputs gates) :
    Fintype.card circuit.AcceptingInputs =
      Fintype.card circuit.AcceptingExtensions := by
  classical
  exact Fintype.card_congr circuit.acceptingInputEquivExtension

/-- The same parsimony law in the finite-sum form used by the public
`CountingProblem.count` definition. -/
theorem accepting_sum_eq_extension_sum
    (circuit : SequentialBooleanCircuit inputs gates) :
    (∑ input : Fin inputs → Bool,
      if circuit.eval input = true then 1 else 0) =
    (∑ assignment : (Fin inputs → Bool) × (Fin gates → Bool),
      if circuit.Consistent assignment.1 assignment.2 ∧
          assignment.2 circuit.output = true then 1 else 0) := by
  classical
  calc
    _ = Fintype.card circuit.AcceptingInputs := by
      rw [Fintype.card_subtype]
      simp only [Finset.sum_boole, Nat.cast_id]
    _ = Fintype.card circuit.AcceptingExtensions :=
      circuit.card_acceptingInputs_eq_extensions
    _ = _ := by
      rw [Fintype.card_subtype]
      simp only [Finset.sum_boole, Nat.cast_id]

end SequentialBooleanCircuit

end Undec.Core.Holant.Problem
