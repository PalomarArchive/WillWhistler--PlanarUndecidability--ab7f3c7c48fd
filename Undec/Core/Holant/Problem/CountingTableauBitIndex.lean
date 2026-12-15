module

public import Undec.Core.Holant.Problem.CountingVerifierInitialRelation

/-!
# Wires for witness bits and a rectangular tableau

The complete circuit input is a witness vector followed by an ordered
array of equally sized row vectors. Explicit `Fin` maps select the
witness, one row, or two adjacent rows. Their evaluation equations
let local verified circuits be reindexed into one global circuit.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.TableauBitIndex

open scoped Classical

/-- Flatten a rectangular array of Boolean rows in time-major order. -/
def flattenRows (time rowBits : ℕ)
    (rows : Fin (time + 1) → Fin rowBits → Bool) :
    Fin ((time + 1) * rowBits) → Bool :=
  fun index =>
    let pair := (finProdFinEquiv :
      Fin (time + 1) × Fin rowBits ≃
        Fin ((time + 1) * rowBits)).symm index
    rows pair.1 pair.2

/-- Witness wires precede all flattened row wires. -/
def input (witnessLength time rowBits : ℕ)
    (witness : Fin witnessLength → Bool)
    (rows : Fin (time + 1) → Fin rowBits → Bool) :
    Fin (witnessLength + (time + 1) * rowBits) → Bool :=
  Fin.append witness (flattenRows time rowBits rows)

def witnessWire (witnessLength time rowBits : ℕ)
    (index : Fin witnessLength) :
    Fin (witnessLength + (time + 1) * rowBits) :=
  Fin.castAdd ((time + 1) * rowBits) index

def rowWire (witnessLength time rowBits : ℕ)
    (step : Fin (time + 1)) (bit : Fin rowBits) :
    Fin (witnessLength + (time + 1) * rowBits) :=
  Fin.natAdd witnessLength
    ((finProdFinEquiv :
      Fin (time + 1) × Fin rowBits ≃
        Fin ((time + 1) * rowBits)) (step, bit))

theorem input_witnessWire
    (witnessLength time rowBits : ℕ)
    (witness : Fin witnessLength → Bool)
    (rows : Fin (time + 1) → Fin rowBits → Bool)
    (index : Fin witnessLength) :
    input witnessLength time rowBits witness rows
      (witnessWire witnessLength time rowBits index) =
        witness index := by
  exact Fin.append_left witness
    (flattenRows time rowBits rows) index

theorem input_rowWire
    (witnessLength time rowBits : ℕ)
    (witness : Fin witnessLength → Bool)
    (rows : Fin (time + 1) → Fin rowBits → Bool)
    (step : Fin (time + 1)) (bit : Fin rowBits) :
    input witnessLength time rowBits witness rows
      (rowWire witnessLength time rowBits step bit) =
        rows step bit := by
  rw [input, rowWire, Fin.append_right]
  simp [flattenRows]

/-- Select the witness bits followed by row zero, matching the input
arity of the initial-row relation circuit. -/
def initialMap (witnessLength time rowBits : ℕ) :
    Fin (witnessLength + rowBits) →
      Fin (witnessLength + (time + 1) * rowBits) :=
  Fin.addCases
    (witnessWire witnessLength time rowBits)
    (rowWire witnessLength time rowBits
      ⟨0, by omega⟩)

theorem input_initialMap
    (witnessLength time rowBits : ℕ)
    (witness : Fin witnessLength → Bool)
    (rows : Fin (time + 1) → Fin rowBits → Bool) :
    input witnessLength time rowBits witness rows ∘
        initialMap witnessLength time rowBits =
      Fin.append witness (rows ⟨0, by omega⟩) := by
  funext index
  refine Fin.addCases
    (motive := fun index =>
      input witnessLength time rowBits witness rows
          (initialMap witnessLength time rowBits index) =
        Fin.append witness (rows ⟨0, by omega⟩) index)
    ?_ ?_ index
  · intro wire
    simp [initialMap, Fin.addCases_left,
      input_witnessWire, Fin.append_left]
  · intro wire
    simp [initialMap, Fin.addCases_right,
      input_rowWire, Fin.append_right]

/-- Select two adjacent rows for one local transition circuit. -/
def transitionMap (witnessLength time rowBits : ℕ)
    (step : Fin time) :
    Fin (rowBits + rowBits) →
      Fin (witnessLength + (time + 1) * rowBits) :=
  Fin.addCases
    (rowWire witnessLength time rowBits
      ⟨step.val, by omega⟩)
    (rowWire witnessLength time rowBits
      ⟨step.val + 1, by omega⟩)

theorem input_transitionMap
    (witnessLength time rowBits : ℕ)
    (witness : Fin witnessLength → Bool)
    (rows : Fin (time + 1) → Fin rowBits → Bool)
    (step : Fin time) :
    input witnessLength time rowBits witness rows ∘
        transitionMap witnessLength time rowBits step =
      Fin.append (rows ⟨step.val, by omega⟩)
        (rows ⟨step.val + 1, by omega⟩) := by
  funext index
  refine Fin.addCases
    (motive := fun index =>
      input witnessLength time rowBits witness rows
          (transitionMap witnessLength time rowBits step index) =
        Fin.append (rows ⟨step.val, by omega⟩)
          (rows ⟨step.val + 1, by omega⟩) index)
    ?_ ?_ index
  · intro wire
    simp [transitionMap, Fin.addCases_left,
      input_rowWire, Fin.append_left]
  · intro wire
    simp only [transitionMap, Fin.addCases_right]
    change input witnessLength time rowBits witness rows
        (rowWire witnessLength time rowBits
          ⟨step.val + 1, by omega⟩ wire) =
      Fin.append (rows ⟨step.val, by omega⟩)
        (rows ⟨step.val + 1, by omega⟩)
        (Fin.natAdd rowBits wire)
    rw [input_rowWire, Fin.append_right]

/-- Select the last row for the accepting-output circuit. -/
def finalMap (witnessLength time rowBits : ℕ) :
    Fin rowBits →
      Fin (witnessLength + (time + 1) * rowBits) :=
  rowWire witnessLength time rowBits ⟨time, by omega⟩

theorem input_finalMap
    (witnessLength time rowBits : ℕ)
    (witness : Fin witnessLength → Bool)
    (rows : Fin (time + 1) → Fin rowBits → Bool) :
    input witnessLength time rowBits witness rows ∘
        finalMap witnessLength time rowBits =
      rows ⟨time, by omega⟩ := by
  funext wire
  exact input_rowWire witnessLength time rowBits
    witness rows ⟨time, by omega⟩ wire

end Undec.Core.Holant.Problem.TableauBitIndex
