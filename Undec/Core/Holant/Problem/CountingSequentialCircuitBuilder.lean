module

public import Undec.Core.Holant.Problem.CountingSequentialCircuit

/-!
# Append one gate to a sequential Boolean circuit

The source #P verifier compiler must generate circuits incrementally.
Appending one gate preserves all earlier values and sets the new output
to the appended gate's Boolean operation. These are the basic verified
builder laws; no TM2 compilation is claimed here.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.SequentialBooleanCircuit

variable {inputs gates : ℕ}

/-- Gate values depend only on the gate table, independent of which
gate the circuit designates as its output. -/
theorem evalAt_eq_of_gate_eq
    (first second : SequentialBooleanCircuit inputs gates)
    (hgate : first.gate = second.gate)
    (input : Fin inputs → Bool) (index : Fin gates) :
    first.evalAt input index = second.evalAt input index := by
  have hpoint : ∀ n : ℕ, ∀ i : Fin gates, i.val = n →
      first.evalAt input i = second.evalAt input i := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro i hi
        unfold SequentialBooleanCircuit.evalAt
        rw [hgate]
        congr 1
        funext earlier
        exact ih earlier.val (by omega)
          ⟨earlier.val, Nat.lt_trans earlier.isLt i.isLt⟩ rfl
  exact hpoint index.val index rfl

/-- Extend a sequential circuit by one final gate. -/
def appendGate (circuit : SequentialBooleanCircuit inputs gates)
    (newGate : SequentialBooleanGate inputs gates) :
    SequentialBooleanCircuit inputs (gates + 1) where
  gate := Fin.snoc (fun index => circuit.gate index) newGate
  output := Fin.last gates

@[simp]
theorem appendGate_gate_castSucc
    (circuit : SequentialBooleanCircuit inputs gates)
    (newGate : SequentialBooleanGate inputs gates)
    (index : Fin gates) :
    (circuit.appendGate newGate).gate index.castSucc =
      circuit.gate index := by
  simp [appendGate]

@[simp]
theorem appendGate_gate_last
    (circuit : SequentialBooleanCircuit inputs gates)
    (newGate : SequentialBooleanGate inputs gates) :
    (circuit.appendGate newGate).gate (Fin.last gates) =
      newGate := by
  simp [appendGate]

/-- Appending a gate leaves the values of every old gate unchanged. -/
theorem appendGate_evalAt_castSucc
    (circuit : SequentialBooleanCircuit inputs gates)
    (newGate : SequentialBooleanGate inputs gates)
    (input : Fin inputs → Bool)
    (index : Fin gates) :
    (circuit.appendGate newGate).evalAt input index.castSucc =
      circuit.evalAt input index := by
  have hpoint : ∀ n : ℕ, ∀ i : Fin gates, i.val = n →
      (circuit.appendGate newGate).evalAt input i.castSucc =
        circuit.evalAt input i := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro i hi
        unfold SequentialBooleanCircuit.evalAt
        rw [appendGate_gate_castSucc]
        congr 1
        funext earlier
        have hlt : earlier.val < n := by
          simpa only [Fin.val_castSucc, hi] using earlier.isLt
        exact ih earlier.val hlt
          ⟨earlier.val, Nat.lt_trans earlier.isLt i.isLt⟩ rfl
  exact hpoint index.val index rfl

/-- The new output is the appended gate applied to earlier gate values. -/
theorem appendGate_eval
    (circuit : SequentialBooleanCircuit inputs gates)
    (newGate : SequentialBooleanGate inputs gates)
    (input : Fin inputs → Bool) :
    (circuit.appendGate newGate).eval input =
      newGate.eval input (circuit.evalAt input) := by
  unfold SequentialBooleanCircuit.eval
  rw [SequentialBooleanCircuit.evalAt]
  change ((circuit.appendGate newGate).gate (Fin.last gates)).eval input
      (fun earlier : Fin gates =>
        (circuit.appendGate newGate).evalAt input
          ⟨earlier.val, by omega⟩) =
      newGate.eval input (circuit.evalAt input)
  rw [appendGate_gate_last]
  congr 1
  funext prior
  exact appendGate_evalAt_castSucc circuit newGate input prior

@[simp]
theorem appendInput_eval
    (circuit : SequentialBooleanCircuit inputs gates)
    (wire : Fin inputs) (input : Fin inputs → Bool) :
    (circuit.appendGate (.input wire)).eval input =
      input wire := by
  simp only [appendGate_eval, SequentialBooleanGate.eval]

@[simp]
theorem appendNeg_eval
    (circuit : SequentialBooleanCircuit inputs gates)
    (wire : Fin gates) (input : Fin inputs → Bool) :
    (circuit.appendGate (.neg wire)).eval input =
      !(circuit.evalAt input wire) := by
  simp only [appendGate_eval, SequentialBooleanGate.eval]

@[simp]
theorem appendConj_eval
    (circuit : SequentialBooleanCircuit inputs gates)
    (first second : Fin gates) (input : Fin inputs → Bool) :
    (circuit.appendGate (.conj first second)).eval input =
      (circuit.evalAt input first && circuit.evalAt input second) := by
  simp only [appendGate_eval, SequentialBooleanGate.eval]

end Undec.Core.Holant.Problem.SequentialBooleanCircuit
