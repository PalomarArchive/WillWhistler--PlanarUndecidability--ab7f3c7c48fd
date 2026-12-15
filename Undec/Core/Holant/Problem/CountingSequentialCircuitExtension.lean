module

public import Undec.Core.Holant.Problem.CountingSequentialCircuitBuilder

/-!
# Value-preserving extensions of sequential Boolean circuits

The verifier-to-circuit compiler builds several gates for each Boolean
expression and each machine instruction. An extension records that all
existing gate values retain their meaning after new gates are appended.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.SequentialBooleanCircuit

variable {inputs start : ℕ}

/-- A circuit with extra gates and a semantic guarantee that every old
gate retains its value. -/
structure Extension
    (base : SequentialBooleanCircuit inputs start) where
  gates : ℕ
  circuit : SequentialBooleanCircuit inputs gates
  grows : start ≤ gates
  preserves : ∀ (input : Fin inputs → Bool) (index : Fin start),
    circuit.evalAt input (index.castLE grows) =
      base.evalAt input index

/-- The empty extension. -/
def Extension.refl
    (base : SequentialBooleanCircuit inputs start) :
    Extension base where
  gates := start
  circuit := base
  grows := le_refl _
  preserves := by intro _ _; rfl

/-- Append one gate to an existing extension. -/
def Extension.append
    {base : SequentialBooleanCircuit inputs start}
    (extension : Extension base)
    (newGate : SequentialBooleanGate inputs extension.gates) :
    Extension base where
  gates := extension.gates + 1
  circuit := extension.circuit.appendGate newGate
  grows := Nat.le_trans extension.grows (Nat.le_succ _)
  preserves := by
    intro input index
    calc
      (extension.circuit.appendGate newGate).evalAt input
          (index.castLE
            (Nat.le_trans extension.grows (Nat.le_succ _))) =
          extension.circuit.evalAt input
            (index.castLE extension.grows) := by
        have heq :
            index.castLE
              (Nat.le_trans extension.grows (Nat.le_succ _)) =
            (index.castLE extension.grows).castSucc := Fin.ext rfl
        rw [heq]
        exact appendGate_evalAt_castSucc extension.circuit
          newGate input (index.castLE extension.grows)
      _ = base.evalAt input index :=
        extension.preserves input index

theorem Extension.append_eval_last
    {base : SequentialBooleanCircuit inputs start}
    (extension : Extension base)
    (newGate : SequentialBooleanGate inputs extension.gates)
    (input : Fin inputs → Bool) :
    (extension.append newGate).circuit.evalAt input
      (Fin.last extension.gates) =
      newGate.eval input (extension.circuit.evalAt input) := by
  exact appendGate_eval extension.circuit newGate input

/-- Compose two value-preserving extensions. -/
def Extension.trans
    {base : SequentialBooleanCircuit inputs start}
    (first : Extension base)
    (second : Extension first.circuit) :
    Extension base where
  gates := second.gates
  circuit := second.circuit
  grows := Nat.le_trans first.grows second.grows
  preserves := by
    intro input index
    calc
      second.circuit.evalAt input
          (index.castLE
            (Nat.le_trans first.grows second.grows)) =
          second.circuit.evalAt input
            ((index.castLE first.grows).castLE second.grows) := by
        congr 1
      _ = first.circuit.evalAt input
            (index.castLE first.grows) :=
        second.preserves input (index.castLE first.grows)
      _ = base.evalAt input index :=
        first.preserves input index

end Undec.Core.Holant.Problem.SequentialBooleanCircuit
