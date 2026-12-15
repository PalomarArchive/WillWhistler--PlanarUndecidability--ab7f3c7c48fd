module

public import Undec.Core.Holant.Problem.CountingCircuitEncoding
public import Undec.Core.Holant.Problem.CountingBooleanExpressionCompiler

/-!
# Explicit numeric gate rows for a Boolean expression

The semantic verifier circuit is built by recursive expression
compilation. This module exposes its gate rows as a direct postfix
numeric operation, with the starting gate offset explicit. That
representation is the specification for a later physical expression
tree writer.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.BooleanExpression

open scoped Classical

/-- The exact postfix numeric rows appended while compiling an
expression after `offset` existing gates. -/
def rawRowsFrom {inputs : ℕ} (offset : ℕ) :
    BooleanExpression inputs → List (List ℕ)
  | .falseExpr => [[0, 0, 0]]
  | .trueExpr => [[1, 0, 0]]
  | .input wire => [[2, wire.val, 0]]
  | .neg child =>
      rawRowsFrom offset child ++
        [[3, offset + child.size - 1, 0]]
  | .conj first second =>
      rawRowsFrom offset first ++
        rawRowsFrom (offset + first.size) second ++
          [[4, offset + first.size - 1,
            offset + first.size + second.size - 1]]

@[simp] theorem rawRowsFrom_length
    {inputs : ℕ} (offset : ℕ)
    (expr : BooleanExpression inputs) :
    (rawRowsFrom offset expr).length = expr.size := by
  induction expr generalizing offset with
  | falseExpr | trueExpr | input _ => rfl
  | neg child ih => simp [rawRowsFrom, size, ih]
  | conj first second ihFirst ihSecond =>
      simp [rawRowsFrom, size, ihFirst, ihSecond]
      omega

end Undec.Core.Holant.Problem.BooleanExpression

namespace Undec.Core.Holant.Problem.SequentialBooleanCircuit

open scoped Classical

/-- Appending one gate appends exactly its three-number public row. -/
theorem appendGate_rawGateRows
    {inputs gates : ℕ}
    (circuit : SequentialBooleanCircuit inputs gates)
    (newGate : SequentialBooleanGate inputs gates) :
    (circuit.appendGate newGate).rawGateRows =
      circuit.rawGateRows ++ [newGate.rawWord] := by
  unfold rawGateRows
  rw [List.ofFn_succ']
  simp [appendGate]

end Undec.Core.Holant.Problem.SequentialBooleanCircuit

namespace Undec.Core.Holant.Problem.BooleanExpression

open scoped Classical

/-- The output of a compiled expression is always its final new gate. -/
theorem compile_output_val
    {inputs start : ℕ}
    (base : SequentialBooleanCircuit inputs start)
    (expr : BooleanExpression inputs) :
    (compile base expr).output.val + 1 =
      start + expr.size := by
  cases expr with
  | falseExpr | trueExpr | input _ =>
      simp [compile, size]
  | neg child =>
      simp [compile, compileNeg, size,
        (compile base child).gateCount]
      omega
  | conj first second =>
      simp [compile, compileConj, size,
        (compile base first).gateCount,
        (compile
          (compile base first).extension.circuit
          second).gateCount]
      omega

/-- The actual compiler appends exactly the explicit postfix numeric
rows. This connects the verifier's semantic expression compiler to a
writer-friendly flat gate table. -/
theorem compile_rawGateRows
    {inputs start : ℕ}
    (base : SequentialBooleanCircuit inputs start)
    (expr : BooleanExpression inputs) :
    (compile base expr).extension.circuit.rawGateRows =
      base.rawGateRows ++ rawRowsFrom start expr := by
  induction expr generalizing start base with
  | falseExpr =>
      change (base.appendGate .falseGate).rawGateRows = _
      rw [SequentialBooleanCircuit.appendGate_rawGateRows]
      rfl
  | trueExpr =>
      change (base.appendGate .trueGate).rawGateRows = _
      rw [SequentialBooleanCircuit.appendGate_rawGateRows]
      rfl
  | input wire =>
      change (base.appendGate (.input wire)).rawGateRows = _
      rw [SequentialBooleanCircuit.appendGate_rawGateRows]
      rfl
  | neg child ih =>
      let built := compile base child
      have hrows := ih base
      have houtput := compile_output_val base child
      have hcount := built.gateCount
      change (built.extension.append
        (.neg built.output)).circuit.rawGateRows = _
      rw [SequentialBooleanCircuit.Extension.append,
        SequentialBooleanCircuit.appendGate_rawGateRows]
      rw [hrows]
      simp only [rawRowsFrom,
        SequentialBooleanGate.rawWord, List.append_assoc]
      have hval : built.output.val =
          start + child.size - 1 := by
        change built.output.val + 1 =
          start + child.size at houtput
        omega
      rw [hval]
  | conj first second ihFirst ihSecond =>
      let left := compile base first
      let right := compile left.extension.circuit second
      let leftWire : Fin right.extension.gates :=
        left.output.castLE right.extension.grows
      have hleft := ihFirst base
      have hright := ihSecond left.extension.circuit
      have hleftCount := left.gateCount
      have hleftOutput := compile_output_val base first
      have hrightOutput :=
        compile_output_val left.extension.circuit second
      change ((left.extension.trans right.extension).append
        (.conj leftWire right.output)).circuit.rawGateRows = _
      rw [SequentialBooleanCircuit.Extension.append,
        SequentialBooleanCircuit.appendGate_rawGateRows]
      change right.extension.circuit.rawGateRows ++
        [SequentialBooleanGate.rawWord
          (SequentialBooleanGate.conj leftWire
            right.output)] = _
      rw [hright, hleft]
      simp only [rawRowsFrom,
        SequentialBooleanGate.rawWord, List.append_assoc]
      have hleftVal : leftWire.val =
          start + first.size - 1 := by
        change left.output.val + 1 =
          start + first.size at hleftOutput
        change left.output.val = _
        omega
      have hrightVal : right.output.val =
          start + first.size + second.size - 1 := by
        change right.output.val + 1 =
          left.extension.gates + second.size at hrightOutput
        omega
      have hrowsShift :
          rawRowsFrom left.extension.gates second =
            rawRowsFrom (start + first.size) second :=
        congrArg (fun n => rawRowsFrom n second) hleftCount
      rw [hrowsShift, hleftVal, hrightVal]

/-- The standalone circuit begins with its one false seed gate,
followed by the expression's postfix rows. -/
theorem closedCircuit_rawGateRows
    {inputs : ℕ} (expr : BooleanExpression inputs) :
    (closedCircuit expr).2.rawGateRows =
      [[0, 0, 0]] ++ rawRowsFrom 1 expr := by
  change (compile (seed inputs) expr).extension.circuit.rawGateRows = _
  rw [compile_rawGateRows]
  rfl

/-- The standalone circuit's output is the final postfix row. -/
theorem closedCircuit_output_val
    {inputs : ℕ} (expr : BooleanExpression inputs) :
    (closedCircuit expr).2.output.val = expr.size := by
  change (compile (seed inputs) expr).output.val = expr.size
  have h := compile_output_val (seed inputs) expr
  change (compile (seed inputs) expr).output.val + 1 =
      1 + expr.size at h
  omega

end Undec.Core.Holant.Problem.BooleanExpression
