module

public import Undec.Core.Holant.Problem.CountingBooleanExpressionRelation

/-!
# One circuit for a full TM2 tableau transition

The public input consists of two adjacent width-`W` row codes. For
each coordinate, the circuit compares the totalized next-step formula
on the first row with the corresponding bit of the second row, then
conjoins all comparisons. Its size is linear in `W`, with constants
depending only on the fixed machine. Correctness and uniqueness are
stated on legal supported, width-bounded row codes.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.TM2TransitionRelationCircuit

open scoped Classical
open Undec.Core.Holant.Problem.BooleanExpression
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2FiniteControlCircuit
open Undec.Core.Holant.Problem.TM2TotalStepCircuit
open Undec.Core.Holant.Problem.TM2MachineStepSize
open Undec.Core.Holant.Problem.TM2DeterministicTableau

/-- Number of one-hot bits in one public boundary row. -/
noncomputable abbrev rowBits (tm : Turing.FinTM2) (width : ℕ) : ℕ :=
  @Fintype.card (BitIndex tm width)
    (bitIndexFintype tm width)

/-- A fixed enumeration of the bit positions of one row. -/
noncomputable def bitList (tm : Turing.FinTM2)
    (width : ℕ) : List (BitIndex tm width) := by
  letI : Fintype (BitIndex tm width) :=
    bitIndexFintype tm width
  exact (Finset.univ : Finset (BitIndex tm width)).toList

theorem mem_bitList (tm : Turing.FinTM2)
    (width : ℕ) (bit : BitIndex tm width) :
    bit ∈ bitList tm width := by
  letI : Fintype (BitIndex tm width) :=
    bitIndexFintype tm width
  simp [bitList]

theorem bitList_length (tm : Turing.FinTM2)
    (width : ℕ) :
    (bitList tm width).length = rowBits tm width := by
  letI : Fintype (BitIndex tm width) :=
    bitIndexFintype tm width
  simp [bitList, rowBits]

/-- Compare the predicted next value of one bit with its second-row
input wire. -/
noncomputable def transitionBit
    (tm : Turing.FinTM2) (width : ℕ)
    (bit : BitIndex tm width) :
    BooleanExpression (rowBits tm width + rowBits tm width) :=
  equal
    ((totalStepFormula tm width bit).reindex
      (Fin.castAdd (rowBits tm width)))
    (.input (Fin.natAdd (rowBits tm width)
      (wire tm width bit)))

theorem transitionBit_eval
    (tm : Turing.FinTM2) (width : ℕ)
    (bit : BitIndex tm width)
    (first second : Fin (rowBits tm width) → Bool) :
    (transitionBit tm width bit).eval
        (Fin.append first second) =
      decide ((totalStepFormula tm width bit).eval first =
        second (wire tm width bit)) := by
  rw [transitionBit, equal_eval, reindex_eval]
  have hleft :
      Fin.append first second ∘
        Fin.castAdd (rowBits tm width) = first := by
    funext index
    exact Fin.append_left first second index
  rw [hleft]
  change decide
    ((totalStepFormula tm width bit).eval first =
      Fin.append first second
        (Fin.natAdd (rowBits tm width)
          (wire tm width bit))) = _
  rw [Fin.append_right]

/-- All one-hot output coordinates are compared in one formula. -/
noncomputable def transitionFormula
    (tm : Turing.FinTM2) (width : ℕ) :
    BooleanExpression (rowBits tm width + rowBits tm width) :=
  bigAnd ((bitList tm width).map (transitionBit tm width))

theorem transitionFormula_eval_true_iff
    (tm : Turing.FinTM2) (width : ℕ)
    (first second : Fin (rowBits tm width) → Bool) :
    (transitionFormula tm width).eval
        (Fin.append first second) = true ↔
      ∀ bit : BitIndex tm width,
        (totalStepFormula tm width bit).eval first =
          second (wire tm width bit) := by
  rw [transitionFormula, bigAnd_eval_true_iff]
  constructor
  · intro hall bit
    have hterm := hall (transitionBit tm width bit)
      (List.mem_map.mpr
        ⟨bit, mem_bitList tm width bit, rfl⟩)
    rw [transitionBit_eval] at hterm
    exact of_decide_eq_true hterm
  · intro hall term hterm
    obtain ⟨bit, _, rfl⟩ := List.mem_map.mp hterm
    rw [transitionBit_eval]
    exact decide_eq_true (hall bit)

/-- The circuit accepts every genuine adjacent boundary pair of the
official totalized TM2 tableau. -/
theorem transitionFormula_correct
    (tm : Turing.FinTM2) (width : ℕ)
    (cfg next : BoundedCfg tm width)
    (hnext : next.val = totalStep tm.step cfg.val) :
    (transitionFormula tm width).eval
        (Fin.append (bitVector tm width cfg)
          (bitVector tm width next)) = true := by
  apply (transitionFormula_eval_true_iff tm width
    (bitVector tm width cfg)
    (bitVector tm width next)).2
  intro bit
  rw [bitVector_wire]
  exact totalStepFormula_correct tm width cfg next hnext bit

/-- Among legal supported width-`W` rows, the transition relation has
the intended unique successor whenever that successor fits width W. -/
theorem eq_next_of_transitionFormula
    (tm : Turing.FinTM2) (width : ℕ)
    (cfg expected candidate : BoundedCfg tm width)
    (hexpected : expected.val = totalStep tm.step cfg.val)
    (hrelation :
      (transitionFormula tm width).eval
        (Fin.append (bitVector tm width cfg)
          (bitVector tm width candidate)) = true) :
    candidate = expected := by
  apply bits_injective tm width
  funext bit
  have hbit := (transitionFormula_eval_true_iff tm width
    (bitVector tm width cfg)
    (bitVector tm width candidate)).1 hrelation bit
  rw [bitVector_wire] at hbit
  have hcorrect :=
    totalStepFormula_correct tm width cfg expected
      hexpected bit
  exact hbit.symm.trans hcorrect

/-- A real sequential circuit for the complete local row equation. -/
noncomputable def transitionCircuit
    (tm : Turing.FinTM2) (width : ℕ) :=
  (transitionFormula tm width).closedCircuit

theorem transitionCircuit_correct
    (tm : Turing.FinTM2) (width : ℕ)
    (cfg next : BoundedCfg tm width)
    (hnext : next.val = totalStep tm.step cfg.val) :
    (transitionCircuit tm width).2.eval
        (Fin.append (bitVector tm width cfg)
          (bitVector tm width next)) = true := by
  rw [transitionCircuit, closedCircuit_correct]
  exact transitionFormula_correct tm width cfg next hnext

/-- Fixed-machine cost of one equality test, including the full
label-selection step expression. -/
noncomputable def bitFormulaBound
    (tm : Turing.FinTM2) : ℕ :=
  2 * (1 + (machineFormulaBound tm + 9) *
    (letI : Fintype tm.Λ := tm.ΛFin
     Fintype.card tm.Λ)) + 10

theorem transitionBit_size_le
    (tm : Turing.FinTM2) (width : ℕ)
    (bit : BitIndex tm width) :
    (transitionBit tm width bit).size ≤
      bitFormulaBound tm := by
  rw [transitionBit, equal_size, reindex_size]
  have hstep := totalStepFormula_size_le tm width bit
  simp only [BooleanExpression.size]
  unfold bitFormulaBound
  omega

theorem transitionFormula_size_le
    (tm : Turing.FinTM2) (width : ℕ) :
    (transitionFormula tm width).size ≤
      1 + (bitFormulaBound tm + 1) *
        (bitBase tm + width * bitPerCell tm) := by
  rw [transitionFormula, bigAnd_size]
  let terms := (bitList tm width).map
    (transitionBit tm width)
  have hsum : (terms.map BooleanExpression.size).sum ≤
      terms.length * bitFormulaBound tm := by
    have hraw := List.sum_le_length_nsmul
      (terms.map BooleanExpression.size)
      (bitFormulaBound tm) (by
        intro value hmem
        obtain ⟨term, hterm, rfl⟩ :=
          List.mem_map.mp hmem
        obtain ⟨bit, _, rfl⟩ :=
          List.mem_map.mp hterm
        exact transitionBit_size_le tm width bit)
    simpa [nsmul_eq_mul] using hraw
  have hlength : terms.length =
      bitBase tm + width * bitPerCell tm := by
    simpa [terms, rowBits, bitIndex_card] using
      bitList_length tm width
  change 1 + (terms.map BooleanExpression.size).sum +
      terms.length ≤
        1 + (bitFormulaBound tm + 1) *
          (bitBase tm + width * bitPerCell tm)
  rw [hlength] at hsum ⊢
  rw [Nat.add_mul]
  rw [Nat.mul_comm (bitBase tm + width * bitPerCell tm)
    (bitFormulaBound tm)] at hsum
  omega

theorem transitionCircuit_gateCount_le
    (tm : Turing.FinTM2) (width : ℕ) :
    (transitionCircuit tm width).1 ≤
      2 + (bitFormulaBound tm + 1) *
        (bitBase tm + width * bitPerCell tm) := by
  rw [transitionCircuit, closedCircuit_gateCount]
  have hsize := transitionFormula_size_le tm width
  omega

end Undec.Core.Holant.Problem.TM2TransitionRelationCircuit
