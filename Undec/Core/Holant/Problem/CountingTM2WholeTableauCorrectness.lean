module

public import Undec.Core.Holant.Problem.CountingTM2WholeTableauSize

/-!
# Canonical raw bit tableaux from the complete circuit

The initial equation fixes row zero to the genuine machine input.
Assuming that genuine step-boundary configurations fit the public
width, the transition equation then fixes each following raw Boolean
row by induction. No one-hot or support premise is imposed on the
alleged circuit input rows: those properties follow because the only
satisfying rows equal the actual coded run.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.TM2WholeTableauCorrectness

open scoped Classical
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2FiniteControlCircuit
open Undec.Core.Holant.Problem.TM2TransitionRelationCircuit
open Undec.Core.Holant.Problem.TM2InitialRelationCircuit
open Undec.Core.Holant.Problem.TM2InitialRowFormula
open Undec.Core.Holant.Problem.TM2TargetRowCircuit
open Undec.Core.Holant.Problem.TM2TotalStepCircuit
open Undec.Core.Holant.Problem.TM2WholeTableauFormula
open Undec.Core.Holant.Problem.TM2DeterministicTableau
open Undec.Core.Holant.Problem.TableauBitIndex

private theorem row_eq_bitVector
    (tm : Turing.FinTM2) (width : ℕ)
    (row : Fin (rowBits tm width) → Bool)
    (cfg : BoundedCfg tm width)
    (hbits : ∀ bit : BitIndex tm width,
      row (wire tm width bit) = bits tm width cfg bit) :
    row = bitVector tm width cfg := by
  letI : Fintype (BitIndex tm width) :=
    bitIndexFintype tm width
  funext index
  let bit := (Fintype.equivFin (BitIndex tm width)).symm index
  have hwire : wire tm width bit = index := by
    simp [wire, bit]
  have h := hbits bit
  rw [hwire] at h
  rw [← bitVector_wire tm width cfg bit] at h
  simpa [hwire] using h

/-- Any satisfying raw bit array is the coded deterministic run for
its witness, regardless of whether the alleged rows were one-hot. -/
theorem rows_eq_expected_of_formula
    (tm : Turing.FinTM2)
    (alphabet : Alphabet → tm.Γ tm.k₀)
    (source : List Bool) (witnessLength time width : ℕ)
    (target : tm.Cfg)
    (witness : Fin witnessLength → Bool)
    (expected : Fin (time + 1) → BoundedCfg tm width)
    (hzero : (expected ⟨0, by omega⟩).val =
      Turing.initList tm
        ((encodeBitPair (source, List.ofFn witness)).map
          alphabet))
    (hstep : ∀ index : Fin time,
      (expected ⟨index.val + 1, by omega⟩).val =
        totalStep tm.step
          (expected ⟨index.val, by omega⟩).val)
    (rows : Fin (time + 1) → Fin (rowBits tm width) → Bool)
    (hformula :
      (formula tm alphabet source witnessLength time width
        target).eval
          (input witnessLength time (rowBits tm width)
            witness rows) = true) :
    ∀ index : Fin (time + 1),
      rows index = bitVector tm width (expected index) := by
  have hparts := (formula_eval_true_iff tm alphabet source
    witnessLength time width target witness rows).1 hformula
  have hpoint : ∀ n : ℕ,
      ∀ index : Fin (time + 1), index.val = n →
        rows index = bitVector tm width (expected index) := by
    intro n
    induction n with
    | zero =>
        intro index hindex
        have hi : index = ⟨0, by omega⟩ := Fin.ext hindex
        rw [hi]
        apply row_eq_bitVector tm width
        intro bit
        have hinit :=
          (initialRelationFormula_eval_true_iff tm alphabet
            source witnessLength width witness
            (rows ⟨0, by omega⟩)).1 hparts.1 bit
        have hactual := initialBitFormula_eval tm alphabet
          source witnessLength width witness
          (expected ⟨0, by omega⟩) hzero bit
        exact hinit.symm.trans hactual
    | succ n ih =>
        intro index hindex
        have hn : n < time := by omega
        let prior : Fin time := ⟨n, hn⟩
        have hprev := ih (⟨n, by omega⟩ : Fin (time + 1)) rfl
        have hi : index = ⟨n + 1, by omega⟩ := Fin.ext hindex
        rw [hi]
        apply row_eq_bitVector tm width
        intro bit
        have htrans := hparts.2.1 prior
        change (transitionFormula tm width).eval
            (Fin.append (rows ⟨n, by omega⟩)
              (rows ⟨n + 1, by omega⟩)) = true at htrans
        rw [hprev] at htrans
        have hbit :=
          (transitionFormula_eval_true_iff tm width
            (bitVector tm width
              (expected ⟨n, by omega⟩))
            (rows ⟨n + 1, by omega⟩)).1 htrans bit
        have hactual := totalStepFormula_correct tm width
          (expected ⟨n, by omega⟩)
          (expected ⟨n + 1, by omega⟩)
          (hstep prior) bit
        exact hbit.symm.trans hactual
  intro index
  exact hpoint index.val index rfl

/-- The unique canonical tableau satisfies the whole circuit exactly
when its final physical configuration equals the supplied target. -/
theorem canonical_formula_iff_target
    (tm : Turing.FinTM2)
    (alphabet : Alphabet → tm.Γ tm.k₀)
    (source : List Bool) (witnessLength time width : ℕ)
    (target : tm.Cfg)
    (witness : Fin witnessLength → Bool)
    (expected : Fin (time + 1) → BoundedCfg tm width)
    (hzero : (expected ⟨0, by omega⟩).val =
      Turing.initList tm
        ((encodeBitPair (source, List.ofFn witness)).map
          alphabet))
    (hstep : ∀ index : Fin time,
      (expected ⟨index.val + 1, by omega⟩).val =
        totalStep tm.step
          (expected ⟨index.val, by omega⟩).val) :
    (formula tm alphabet source witnessLength time width
      target).eval
        (input witnessLength time (rowBits tm width)
          witness (fun index => bitVector tm width
            (expected index))) = true ↔
      (expected ⟨time, by omega⟩).val = target := by
  rw [formula_eval_true_iff]
  constructor
  · intro h
    exact (targetFormula_correct tm width target
      (expected ⟨time, by omega⟩)).1 h.2.2
  · intro htarget
    refine ⟨?_, ?_, ?_⟩
    · exact initialRelationFormula_correct tm alphabet
        source witnessLength width witness
        (expected ⟨0, by omega⟩) hzero
    · intro index
      exact transitionFormula_correct tm width
        (expected ⟨index.val, by omega⟩)
        (expected ⟨index.val + 1, by omega⟩)
        (hstep index)
    · exact (targetFormula_correct tm width target
        (expected ⟨time, by omega⟩)).2 htarget

/-- Exact satisfying-assignment characterization for raw rows. -/
theorem formula_eval_iff_canonical_and_target
    (tm : Turing.FinTM2)
    (alphabet : Alphabet → tm.Γ tm.k₀)
    (source : List Bool) (witnessLength time width : ℕ)
    (target : tm.Cfg)
    (witness : Fin witnessLength → Bool)
    (expected : Fin (time + 1) → BoundedCfg tm width)
    (hzero : (expected ⟨0, by omega⟩).val =
      Turing.initList tm
        ((encodeBitPair (source, List.ofFn witness)).map
          alphabet))
    (hstep : ∀ index : Fin time,
      (expected ⟨index.val + 1, by omega⟩).val =
        totalStep tm.step
          (expected ⟨index.val, by omega⟩).val)
    (rows : Fin (time + 1) → Fin (rowBits tm width) → Bool) :
    (formula tm alphabet source witnessLength time width
      target).eval
        (input witnessLength time (rowBits tm width)
          witness rows) = true ↔
      rows = (fun index => bitVector tm width (expected index)) ∧
        (expected ⟨time, by omega⟩).val = target := by
  constructor
  · intro h
    have hrows := rows_eq_expected_of_formula tm alphabet
      source witnessLength time width target witness expected
      hzero hstep rows h
    have heq : rows =
        fun index => bitVector tm width (expected index) := by
      funext index
      exact hrows index
    refine ⟨heq, ?_⟩
    subst rows
    exact (canonical_formula_iff_target tm alphabet source
      witnessLength time width target witness expected
      hzero hstep).1 h
  · rintro ⟨hrows, htarget⟩
    subst rows
    exact (canonical_formula_iff_target tm alphabet source
      witnessLength time width target witness expected
      hzero hstep).2 htarget

end Undec.Core.Holant.Problem.TM2WholeTableauCorrectness
