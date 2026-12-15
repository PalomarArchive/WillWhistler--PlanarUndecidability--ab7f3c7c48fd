module

public import Undec.Core.Holant.Problem.CountingSequentialCircuitExtension

/-!
# Linear-size compilation of Boolean expressions

Each formula node adds exactly one gate to a sequential Boolean circuit.
The compiler preserves every gate already in the input circuit and
proves that its returned output wire evaluates to the formula. This is
the reusable expression layer for a later symbolic TM2 interpreter.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- Boolean expressions over a fixed collection of external input
wires. Disjunction and conditionals are definable from these nodes. -/
inductive BooleanExpression (inputs : ℕ) where
  | falseExpr : BooleanExpression inputs
  | trueExpr : BooleanExpression inputs
  | input : Fin inputs → BooleanExpression inputs
  | neg : BooleanExpression inputs → BooleanExpression inputs
  | conj : BooleanExpression inputs →
      BooleanExpression inputs → BooleanExpression inputs

namespace BooleanExpression

def eval {inputs : ℕ} (expr : BooleanExpression inputs)
    (input : Fin inputs → Bool) : Bool :=
  match expr with
  | .falseExpr => false
  | .trueExpr => true
  | .input wire => input wire
  | .neg child => !(child.eval input)
  | .conj first second => first.eval input && second.eval input

def size {inputs : ℕ} : BooleanExpression inputs → ℕ
  | .falseExpr => 1
  | .trueExpr => 1
  | .input _ => 1
  | .neg child => child.size + 1
  | .conj first second => first.size + second.size + 1

/-- The Boolean expression for a constant value. -/
def ofBool {inputs : ℕ} (value : Bool) : BooleanExpression inputs :=
  if value then .trueExpr else .falseExpr

theorem eval_ofBool {inputs : ℕ} (value : Bool) (input : Fin inputs → Bool) :
    (ofBool (inputs := inputs) value).eval input = value := by
  cases value <;> rfl

theorem size_ofBool {inputs : ℕ} (value : Bool) :
    (ofBool (inputs := inputs) value).size = 1 := by
  cases value <;> rfl

/-- A compiled expression extends an existing circuit, preserves all
old gate values, and designates the expression's correctly evaluated
output wire. -/
structure Compilation {inputs start : ℕ}
    (base : SequentialBooleanCircuit inputs start)
    (expr : BooleanExpression inputs) where
  extension : SequentialBooleanCircuit.Extension base
  output : Fin extension.gates
  gateCount : extension.gates = start + expr.size
  correct : ∀ input : Fin inputs → Bool,
    extension.circuit.evalAt input output = expr.eval input

def compileNeg {inputs start : ℕ}
    (base : SequentialBooleanCircuit inputs start)
    {child : BooleanExpression inputs}
    (built : Compilation base child) : Compilation base (.neg child) := by
  let extension := built.extension.append
    (SequentialBooleanGate.neg built.output)
  refine ⟨extension, Fin.last built.extension.gates, ?_, ?_⟩
  · have hcount := built.gateCount
    simp only [extension, SequentialBooleanCircuit.Extension.append,
      BooleanExpression.size]
    omega
  · intro input
    change (built.extension.append
        (SequentialBooleanGate.neg built.output)).circuit.evalAt
        input (Fin.last built.extension.gates) =
      (!(child.eval input))
    rw [SequentialBooleanCircuit.Extension.append_eval_last]
    change (!(built.extension.circuit.evalAt input built.output)) =
      (!(child.eval input))
    rw [built.correct input]

def compileConj {inputs start : ℕ}
    (base : SequentialBooleanCircuit inputs start)
    {first second : BooleanExpression inputs}
    (left : Compilation base first)
    (right : Compilation left.extension.circuit second) :
    Compilation base (.conj first second) := by
  let combined := left.extension.trans right.extension
  let leftWire : Fin right.extension.gates :=
    left.output.castLE right.extension.grows
  let extension := combined.append
    (SequentialBooleanGate.conj leftWire right.output)
  refine ⟨extension, Fin.last right.extension.gates, ?_, ?_⟩
  · have hleft := left.gateCount
    have hright := right.gateCount
    simp only [extension, SequentialBooleanCircuit.Extension.append,
      combined, SequentialBooleanCircuit.Extension.trans,
      BooleanExpression.size]
    omega
  · intro input
    change (combined.append
        (SequentialBooleanGate.conj leftWire right.output)).circuit.evalAt
        input (Fin.last right.extension.gates) =
      (first.eval input && second.eval input)
    calc
      _ = (SequentialBooleanGate.conj leftWire right.output).eval
            input (combined.circuit.evalAt input) :=
          SequentialBooleanCircuit.Extension.append_eval_last
            combined (SequentialBooleanGate.conj leftWire right.output)
            input
      _ = (first.eval input && second.eval input) := by
          change
            (right.extension.circuit.evalAt input leftWire &&
              right.extension.circuit.evalAt input right.output) =
            (first.eval input && second.eval input)
          rw [right.extension.preserves input left.output,
            left.correct input, right.correct input]

/-- Compile a Boolean expression with exactly one new gate per node. -/
def compile {inputs start : ℕ}
    (base : SequentialBooleanCircuit inputs start) :
    (expr : BooleanExpression inputs) → Compilation base expr
  | .falseExpr => by
      let extension :=
        (SequentialBooleanCircuit.Extension.refl base).append
          SequentialBooleanGate.falseGate
      refine ⟨extension, Fin.last start, ?_, ?_⟩
      · rfl
      · intro input
        exact SequentialBooleanCircuit.Extension.append_eval_last
          (SequentialBooleanCircuit.Extension.refl base)
          SequentialBooleanGate.falseGate input
  | .trueExpr => by
      let extension :=
        (SequentialBooleanCircuit.Extension.refl base).append
          SequentialBooleanGate.trueGate
      refine ⟨extension, Fin.last start, ?_, ?_⟩
      · rfl
      · intro input
        exact SequentialBooleanCircuit.Extension.append_eval_last
          (SequentialBooleanCircuit.Extension.refl base)
          SequentialBooleanGate.trueGate input
  | .input wire => by
      let extension :=
        (SequentialBooleanCircuit.Extension.refl base).append
          (SequentialBooleanGate.input wire)
      refine ⟨extension, Fin.last start, ?_, ?_⟩
      · rfl
      · intro input
        exact SequentialBooleanCircuit.Extension.append_eval_last
          (SequentialBooleanCircuit.Extension.refl base)
          (SequentialBooleanGate.input wire) input
  | .neg child => compileNeg base (compile base child)
  | .conj first second => by
      let left := compile base first
      let right := compile left.extension.circuit second
      exact compileConj base left right

/-- A one-gate seed. The sequential circuit type designates an output,
so an empty gate table is not a valid seed. -/
def seed (inputs : ℕ) : SequentialBooleanCircuit inputs 1 where
  gate := fun _ => SequentialBooleanGate.falseGate
  output := 0

/-- An expression as a standalone sequential circuit. -/
def closedCircuit {inputs : ℕ}
    (expr : BooleanExpression inputs) :
    Σ gates : ℕ, SequentialBooleanCircuit inputs gates :=
  let built := compile (seed inputs) expr
  ⟨built.extension.gates,
    ⟨built.extension.circuit.gate, built.output⟩⟩

theorem closedCircuit_gateCount {inputs : ℕ}
    (expr : BooleanExpression inputs) :
    (closedCircuit expr).1 = 1 + expr.size := by
  exact (compile (seed inputs) expr).gateCount

theorem closedCircuit_correct {inputs : ℕ}
    (expr : BooleanExpression inputs)
    (input : Fin inputs → Bool) :
    (closedCircuit expr).2.eval input = expr.eval input := by
  let built := compile (seed inputs) expr
  change
    (⟨built.extension.circuit.gate, built.output⟩ :
      SequentialBooleanCircuit inputs built.extension.gates).evalAt
      input built.output = expr.eval input
  calc
    _ = built.extension.circuit.evalAt input built.output := by
      apply SequentialBooleanCircuit.evalAt_eq_of_gate_eq
      rfl
    _ = expr.eval input := built.correct input

end BooleanExpression

end Undec.Core.Holant.Problem
