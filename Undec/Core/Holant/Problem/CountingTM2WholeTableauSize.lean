module

public import Undec.Core.Holant.Problem.CountingTM2WholeTableauFormula

/-!
# Gate bound for the complete fixed-time tableau circuit

The local initial, transition and final row relations each have size
linear in the public row bit count. Reindexing preserves size; the
finite conjunction over `time` transitions therefore has a gate bound
linear in `time * rowBits`. For a public verifier both factors already
have source-length polynomial bounds.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.TM2WholeTableauSize

open scoped Classical
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem.BooleanExpression
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2TransitionRelationCircuit
open Undec.Core.Holant.Problem.TM2InitialRelationCircuit
open Undec.Core.Holant.Problem.TM2TargetRowCircuit
open Undec.Core.Holant.Problem.TM2WholeTableauFormula

private theorem transitionTerms_size_sum_le
    (tm : Turing.FinTM2) (witnessLength time width : ℕ) :
    ((transitionTerms tm witnessLength time width).map
      BooleanExpression.size).sum ≤
      time * (1 + (bitFormulaBound tm + 1) *
        rowBits tm width) := by
  let terms := transitionTerms tm witnessLength time width
  have hsum := List.sum_le_length_nsmul
    (terms.map BooleanExpression.size)
    (1 + (bitFormulaBound tm + 1) * rowBits tm width)
    (by
      intro value hvalue
      obtain ⟨term, hterm, rfl⟩ :=
        List.mem_map.mp hvalue
      obtain ⟨index, rfl⟩ := by
        simpa [terms, transitionTerms] using
          (List.mem_ofFn' (fun index : Fin time =>
            (transitionFormula tm width).reindex
              (Undec.Core.Holant.Problem.TableauBitIndex.transitionMap
                witnessLength time (rowBits tm width) index))
            term).mp hterm
      rw [reindex_size]
      have h := transitionFormula_size_le tm width
      simpa [rowBits, bitIndex_card] using h)
  have hlength : terms.length = time := by
    simp [terms, transitionTerms]
  simpa [hlength, nsmul_eq_mul] using hsum

private theorem initial_size_le
    (tm : Turing.FinTM2)
    (alphabet : Alphabet → tm.Γ tm.k₀)
    (source : List Bool) (witnessLength width : ℕ) :
    (initialRelationFormula tm alphabet source
      witnessLength width).size ≤
      1 + 33 * rowBits tm width := by
  have h := initialRelationCircuit_gateCount_le tm alphabet
    source witnessLength width
  rw [initialRelationCircuit,
    closedCircuit_gateCount] at h
  change (initialRelationFormula tm alphabet source
    witnessLength width).size ≤
      1 + 33 *
        (@Fintype.card (BitIndex tm width)
          (bitIndexFintype tm width))
  rw [bitIndex_card]
  omega

/-- Source-independent form of the full circuit gate budget. -/
noncomputable def gateBound
    (tm : Turing.FinTM2) (time width : ℕ) : ℕ :=
  let row := bitBase tm + width * bitPerCell tm
  6 + 36 * row +
    time * (1 + (bitFormulaBound tm + 1) * row) + time

noncomputable def circuit
    (tm : Turing.FinTM2)
    (alphabet : Alphabet → tm.Γ tm.k₀)
    (source : List Bool) (witnessLength time width : ℕ)
    (target : tm.Cfg) :=
  (formula tm alphabet source witnessLength time width
    target).closedCircuit

theorem circuit_gateCount_le
    (tm : Turing.FinTM2)
    (alphabet : Alphabet → tm.Γ tm.k₀)
    (source : List Bool) (witnessLength time width : ℕ)
    (target : tm.Cfg) :
    (circuit tm alphabet source witnessLength time width
      target).1 ≤ gateBound tm time width := by
  have hinit := initial_size_le tm alphabet source
    witnessLength width
  have htransition := transitionTerms_size_sum_le
    tm witnessLength time width
  have hfinal := targetFormula_size_le tm width target
  have hlength :
      (transitionTerms tm witnessLength time width).length =
        time := by
    simp [transitionTerms]
  rw [circuit, closedCircuit_gateCount]
  unfold formula
  simp only [BooleanExpression.size, reindex_size,
    bigAnd_size]
  rw [hlength]
  change _ ≤
    6 + 36 * (bitBase tm + width * bitPerCell tm) +
      time * (1 + (bitFormulaBound tm + 1) *
        (bitBase tm + width * bitPerCell tm)) + time
  have hrow := bitIndex_card tm width
  change @Fintype.card (BitIndex tm width)
    (bitIndexFintype tm width) =
      bitBase tm + width * bitPerCell tm at hrow
  change (targetFormula tm width target).size ≤
    1 + 3 * (@Fintype.card (BitIndex tm width)
      (bitIndexFintype tm width)) at hfinal
  change (initialRelationFormula tm alphabet source
    witnessLength width).size ≤
      1 + 33 * (@Fintype.card (BitIndex tm width)
        (bitIndexFintype tm width)) at hinit
  change ((transitionTerms tm witnessLength time width).map
      BooleanExpression.size).sum ≤
      time * (1 + (bitFormulaBound tm + 1) *
        (@Fintype.card (BitIndex tm width)
          (bitIndexFintype tm width))) at htransition
  rw [hrow] at hinit htransition hfinal
  omega

end Undec.Core.Holant.Problem.TM2WholeTableauSize
