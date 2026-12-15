module

public import Undec.Core.Holant.Problem.CountingVerifierWholeTableauCircuit

/-!
# Equivalence between flat circuit inputs and rectangular tableaux

The complete circuit input is a lossless concatenation of a witness
and a rectangular bit tableau. Its inverse reads the explicitly
verified witness and row wires. This equivalence lets the unique-row
theorem yield an exact counting statement for ordinary circuit input
assignments.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.TableauBitIndex

open scoped Classical

def decodeWitness (witnessLength time rowBits : ℕ)
    (assignment :
      Fin (witnessLength + (time + 1) * rowBits) → Bool) :
    Fin witnessLength → Bool :=
  fun index =>
    assignment (witnessWire witnessLength time rowBits index)

def decodeRows (witnessLength time rowBits : ℕ)
    (assignment :
      Fin (witnessLength + (time + 1) * rowBits) → Bool) :
    Fin (time + 1) → Fin rowBits → Bool :=
  fun step bit =>
    assignment (rowWire witnessLength time rowBits step bit)

theorem decodeWitness_input
    (witnessLength time rowBits : ℕ)
    (witness : Fin witnessLength → Bool)
    (rows : Fin (time + 1) → Fin rowBits → Bool) :
    decodeWitness witnessLength time rowBits
      (input witnessLength time rowBits witness rows) =
        witness := by
  funext index
  exact input_witnessWire witnessLength time rowBits
    witness rows index

theorem decodeRows_input
    (witnessLength time rowBits : ℕ)
    (witness : Fin witnessLength → Bool)
    (rows : Fin (time + 1) → Fin rowBits → Bool) :
    decodeRows witnessLength time rowBits
      (input witnessLength time rowBits witness rows) =
        rows := by
  funext step bit
  exact input_rowWire witnessLength time rowBits
    witness rows step bit

theorem input_decode
    (witnessLength time rowBits : ℕ)
    (assignment :
      Fin (witnessLength + (time + 1) * rowBits) → Bool) :
    input witnessLength time rowBits
      (decodeWitness witnessLength time rowBits assignment)
      (decodeRows witnessLength time rowBits assignment) =
        assignment := by
  funext index
  refine Fin.addCases
    (motive := fun index =>
      input witnessLength time rowBits
          (decodeWitness witnessLength time rowBits assignment)
          (decodeRows witnessLength time rowBits assignment)
          index = assignment index)
    ?_ ?_ index
  · intro wire
    change
      input witnessLength time rowBits
          (decodeWitness witnessLength time rowBits assignment)
          (decodeRows witnessLength time rowBits assignment)
          (witnessWire witnessLength time rowBits wire) =
        assignment (witnessWire witnessLength time rowBits wire)
    rw [input_witnessWire]
    rfl
  · intro flat
    let pair := (finProdFinEquiv :
      Fin (time + 1) × Fin rowBits ≃
        Fin ((time + 1) * rowBits)).symm flat
    have hflat :
        (finProdFinEquiv :
          Fin (time + 1) × Fin rowBits ≃
            Fin ((time + 1) * rowBits)) pair = flat := by
      exact Equiv.apply_symm_apply _ flat
    have hwire :
        rowWire witnessLength time rowBits pair.1 pair.2 =
          Fin.natAdd witnessLength flat := by
      simp [rowWire, hflat]
    calc
      input witnessLength time rowBits
          (decodeWitness witnessLength time rowBits assignment)
          (decodeRows witnessLength time rowBits assignment)
          (Fin.natAdd witnessLength flat) =
        input witnessLength time rowBits
          (decodeWitness witnessLength time rowBits assignment)
          (decodeRows witnessLength time rowBits assignment)
          (rowWire witnessLength time rowBits pair.1 pair.2) := by
            rw [hwire]
      _ = decodeRows witnessLength time rowBits assignment
            pair.1 pair.2 :=
          input_rowWire witnessLength time rowBits _ _ _ _
      _ = assignment (Fin.natAdd witnessLength flat) := by
          simp [decodeRows, hwire]

/-- Flattening witness and row bits is a genuine equivalence of
Boolean assignment spaces. -/
def inputEquiv (witnessLength time rowBits : ℕ) :
    ((Fin witnessLength → Bool) ×
      (Fin (time + 1) → Fin rowBits → Bool)) ≃
        (Fin (witnessLength + (time + 1) * rowBits) → Bool) where
  toFun := fun pair =>
    input witnessLength time rowBits pair.1 pair.2
  invFun := fun assignment =>
    (decodeWitness witnessLength time rowBits assignment,
      decodeRows witnessLength time rowBits assignment)
  left_inv := by
    rintro ⟨witness, rows⟩
    apply Prod.ext
    · exact decodeWitness_input witnessLength time rowBits
        witness rows
    · exact decodeRows_input witnessLength time rowBits
        witness rows
  right_inv := input_decode witnessLength time rowBits

end Undec.Core.Holant.Problem.TableauBitIndex
