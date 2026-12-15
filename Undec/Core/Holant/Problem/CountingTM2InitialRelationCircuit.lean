module

public import Undec.Core.Holant.Problem.CountingTM2InitialRowFormula

/-!
# One circuit for the complete initial TM2 row equation

The circuit's public inputs are the witness bits followed by the
initial row code. For each row coordinate it compares the witness
dependent expected bit with the supplied row bit. The conjunction of
all comparisons is a real sequential Boolean circuit, linear in row
width and exact on legal supported configurations.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.TM2InitialRelationCircuit

open scoped Classical
open Undec.Core.Holant.Problem.BooleanExpression
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2FiniteControlCircuit
open Undec.Core.Holant.Problem.TM2TransitionRelationCircuit
open Undec.Core.Holant.Problem.TM2InitialRowFormula

/-- One expected-initial-bit comparison. -/
noncomputable def initialRelationBit
    (tm : Turing.FinTM2)
    (alphabet : Undec.Core.Holant.Statement.Alphabet → tm.Γ tm.k₀)
    (source : List Bool) (witnessLength width : ℕ)
    (bit : BitIndex tm width) :
    BooleanExpression (witnessLength + rowBits tm width) :=
  equal
    ((initialBitFormula tm alphabet source witnessLength
      width bit).reindex
        (Fin.castAdd (rowBits tm width)))
    (.input (Fin.natAdd witnessLength (wire tm width bit)))

theorem initialRelationBit_eval
    (tm : Turing.FinTM2)
    (alphabet : Undec.Core.Holant.Statement.Alphabet → tm.Γ tm.k₀)
    (source : List Bool) (witnessLength width : ℕ)
    (bit : BitIndex tm width)
    (witness : Fin witnessLength → Bool)
    (row : Fin (rowBits tm width) → Bool) :
    (initialRelationBit tm alphabet source witnessLength
      width bit).eval (Fin.append witness row) =
      decide
        ((initialBitFormula tm alphabet source witnessLength
          width bit).eval witness =
          row (wire tm width bit)) := by
  rw [initialRelationBit, equal_eval, reindex_eval]
  have hleft :
      Fin.append witness row ∘
        Fin.castAdd (rowBits tm width) = witness := by
    funext index
    exact Fin.append_left witness row index
  rw [hleft]
  change decide
    ((initialBitFormula tm alphabet source witnessLength
      width bit).eval witness =
      Fin.append witness row
        (Fin.natAdd witnessLength (wire tm width bit))) = _
  rw [Fin.append_right]

/-- All initial row coordinates are tested together. -/
noncomputable def initialRelationFormula
    (tm : Turing.FinTM2)
    (alphabet : Undec.Core.Holant.Statement.Alphabet → tm.Γ tm.k₀)
    (source : List Bool) (witnessLength width : ℕ) :
    BooleanExpression (witnessLength + rowBits tm width) :=
  bigAnd ((bitList tm width).map
    (initialRelationBit tm alphabet source
      witnessLength width))

theorem initialRelationFormula_eval_true_iff
    (tm : Turing.FinTM2)
    (alphabet : Undec.Core.Holant.Statement.Alphabet → tm.Γ tm.k₀)
    (source : List Bool) (witnessLength width : ℕ)
    (witness : Fin witnessLength → Bool)
    (row : Fin (rowBits tm width) → Bool) :
    (initialRelationFormula tm alphabet source
      witnessLength width).eval
        (Fin.append witness row) = true ↔
      ∀ bit : BitIndex tm width,
        (initialBitFormula tm alphabet source witnessLength
          width bit).eval witness =
          row (wire tm width bit) := by
  rw [initialRelationFormula, bigAnd_eval_true_iff]
  constructor
  · intro hall bit
    have hterm := hall
      (initialRelationBit tm alphabet source
        witnessLength width bit)
      (List.mem_map.mpr
        ⟨bit, mem_bitList tm width bit, rfl⟩)
    rw [initialRelationBit_eval] at hterm
    exact of_decide_eq_true hterm
  · intro hall term hterm
    obtain ⟨bit, _, rfl⟩ := List.mem_map.mp hterm
    rw [initialRelationBit_eval]
    exact decide_eq_true (hall bit)

theorem initialRelationFormula_correct
    (tm : Turing.FinTM2)
    (alphabet : Undec.Core.Holant.Statement.Alphabet → tm.Γ tm.k₀)
    (source : List Bool) (witnessLength width : ℕ)
    (witness : Fin witnessLength → Bool)
    (cfg : BoundedCfg tm width)
    (hcfg : cfg.val = Turing.initList tm
      ((Undec.Core.Holant.Statement.encodeBitPair
        (source, List.ofFn witness)).map alphabet)) :
    (initialRelationFormula tm alphabet source
      witnessLength width).eval
        (Fin.append witness (bitVector tm width cfg)) = true := by
  apply (initialRelationFormula_eval_true_iff tm alphabet
    source witnessLength width witness
    (bitVector tm width cfg)).2
  intro bit
  rw [bitVector_wire]
  exact initialBitFormula_eval tm alphabet source
    witnessLength width witness cfg hcfg bit

/-- Given one legal initial configuration, its row code is the unique
legal row satisfying the witness-dependent initial relation. -/
theorem eq_initial_of_relation
    (tm : Turing.FinTM2)
    (alphabet : Undec.Core.Holant.Statement.Alphabet → tm.Γ tm.k₀)
    (source : List Bool) (witnessLength width : ℕ)
    (witness : Fin witnessLength → Bool)
    (expected candidate : BoundedCfg tm width)
    (hexpected : expected.val = Turing.initList tm
      ((Undec.Core.Holant.Statement.encodeBitPair
        (source, List.ofFn witness)).map alphabet))
    (hrelation :
      (initialRelationFormula tm alphabet source
        witnessLength width).eval
          (Fin.append witness
            (bitVector tm width candidate)) = true) :
    candidate = expected := by
  apply bits_injective tm width
  funext bit
  have hbit :=
    (initialRelationFormula_eval_true_iff tm alphabet
      source witnessLength width witness
      (bitVector tm width candidate)).1 hrelation bit
  rw [bitVector_wire] at hbit
  have hcorrect := initialBitFormula_eval tm alphabet source
    witnessLength width witness expected hexpected bit
  exact hbit.symm.trans hcorrect

noncomputable def initialRelationCircuit
    (tm : Turing.FinTM2)
    (alphabet : Undec.Core.Holant.Statement.Alphabet → tm.Γ tm.k₀)
    (source : List Bool) (witnessLength width : ℕ) :=
  (initialRelationFormula tm alphabet source
    witnessLength width).closedCircuit

theorem initialRelationCircuit_correct
    (tm : Turing.FinTM2)
    (alphabet : Undec.Core.Holant.Statement.Alphabet → tm.Γ tm.k₀)
    (source : List Bool) (witnessLength width : ℕ)
    (witness : Fin witnessLength → Bool)
    (cfg : BoundedCfg tm width)
    (hcfg : cfg.val = Turing.initList tm
      ((Undec.Core.Holant.Statement.encodeBitPair
        (source, List.ofFn witness)).map alphabet)) :
    (initialRelationCircuit tm alphabet source
      witnessLength width).2.eval
        (Fin.append witness (bitVector tm width cfg)) = true := by
  rw [initialRelationCircuit, closedCircuit_correct]
  exact initialRelationFormula_correct tm alphabet source
    witnessLength width witness cfg hcfg

theorem initialRelationBit_size_le
    (tm : Turing.FinTM2)
    (alphabet : Undec.Core.Holant.Statement.Alphabet → tm.Γ tm.k₀)
    (source : List Bool) (witnessLength width : ℕ)
    (bit : BitIndex tm width) :
    (initialRelationBit tm alphabet source witnessLength
      width bit).size ≤ 32 := by
  rw [initialRelationBit, equal_size, reindex_size]
  have hbit := initialBitFormula_size_le tm alphabet source
    witnessLength width bit
  simp only [BooleanExpression.size]
  omega

theorem initialRelationCircuit_gateCount_le
    (tm : Turing.FinTM2)
    (alphabet : Undec.Core.Holant.Statement.Alphabet → tm.Γ tm.k₀)
    (source : List Bool) (witnessLength width : ℕ) :
    (initialRelationCircuit tm alphabet source
      witnessLength width).1 ≤
      2 + 33 * (bitBase tm + width * bitPerCell tm) := by
  rw [initialRelationCircuit, closedCircuit_gateCount,
    initialRelationFormula, bigAnd_size]
  let terms := (bitList tm width).map
    (initialRelationBit tm alphabet source
      witnessLength width)
  have hsum : (terms.map BooleanExpression.size).sum ≤
      32 * terms.length := by
    have hraw := List.sum_le_length_nsmul
      (terms.map BooleanExpression.size) 32 (by
        intro value hvalue
        obtain ⟨term, hterm, rfl⟩ :=
          List.mem_map.mp hvalue
        obtain ⟨bit, _, rfl⟩ :=
          List.mem_map.mp hterm
        exact initialRelationBit_size_le tm alphabet source
          witnessLength width bit)
    simpa [nsmul_eq_mul, Nat.mul_comm] using hraw
  have hlength : terms.length =
      bitBase tm + width * bitPerCell tm := by
    simpa [terms, rowBits, bitIndex_card] using
      bitList_length tm width
  change 1 + (1 + (terms.map BooleanExpression.size).sum +
      terms.length) ≤
        2 + 33 * (bitBase tm + width * bitPerCell tm)
  rw [hlength] at hsum ⊢
  omega

end Undec.Core.Holant.Problem.TM2InitialRelationCircuit
