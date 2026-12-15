module

public import Undec.Core.Holant.Problem.CountingSymbolicInputWord

/-!
# Uniform formulas for the TM2 initial row

For a fixed source word and a variable witness, each initial-row bit
is a Boolean formula over the witness bits alone. Control bits and
other stacks are constants. An input-stack bit reads at most one
symbolic input-word cell, whose formula size is bounded by 11. The
semantic theorem uses the actual `Turing.initList` configuration.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.TM2InitialRowFormula

open scoped Classical
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem.BooleanExpression
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2FiniteControlCircuit
open Undec.Core.Holant.Problem.SymbolicInputWord

/-- One Boolean expression for an initial configuration's one-hot
coordinate. The paired input is first converted through the fixed
machine's input alphabet. -/
noncomputable def initialBitFormula
    (tm : Turing.FinTM2)
    (alphabet : Alphabet → tm.Γ tm.k₀)
    (source : List Bool) (witnessLength width : ℕ) :
    BitIndex tm width → BooleanExpression witnessLength := by
  classical
  intro bit
  cases bit with
  | inl label =>
      exact BooleanExpression.ofBool (decide (some tm.main = label))
  | inr other =>
      cases other with
      | inl state =>
          exact BooleanExpression.ofBool (decide (tm.initialState = state))
      | inr triple =>
          rcases triple with ⟨k, index, candidate⟩
          by_cases hk : k = tm.k₀
          · subst k
            exact wordBit
              (machineInputCells tm alphabet source witnessLength)
              index.val (candidate.map Subtype.val)
          · exact BooleanExpression.ofBool (decide (none = candidate))

/-- Each initial-row coordinate has constant formula size, including
the source and witness input stack. -/
theorem initialBitFormula_size_le
    (tm : Turing.FinTM2)
    (alphabet : Alphabet → tm.Γ tm.k₀)
    (source : List Bool) (witnessLength width : ℕ)
    (bit : BitIndex tm width) :
    (initialBitFormula tm alphabet source witnessLength
      width bit).size ≤ 11 := by
  cases bit with
  | inl label =>
      simp [initialBitFormula, BooleanExpression.size_ofBool]
  | inr other =>
      cases other with
      | inl state =>
          simp [initialBitFormula, BooleanExpression.size_ofBool]
      | inr triple =>
          rcases triple with ⟨k, index, candidate⟩
          by_cases hk : k = tm.k₀
          · subst k
            simpa [initialBitFormula] using
              (wordBit_size_le
                (machineInputCells tm alphabet source witnessLength)
                index.val (candidate.map Subtype.val))
          · simp [initialBitFormula, hk, BooleanExpression.size_ofBool]

/-- The formula evaluates to the actual initial physical row bit on
any supported width-bounded package of `Turing.initList`. -/
theorem initialBitFormula_eval
    (tm : Turing.FinTM2)
    (alphabet : Alphabet → tm.Γ tm.k₀)
    (source : List Bool) (witnessLength width : ℕ)
    (witness : Fin witnessLength → Bool)
    (cfg : BoundedCfg tm width)
    (hcfg : cfg.val = Turing.initList tm
      ((encodeBitPair (source, List.ofFn witness)).map
        alphabet))
    (bit : BitIndex tm width) :
    (initialBitFormula tm alphabet source witnessLength
      width bit).eval witness =
      bits tm width cfg bit := by
  classical
  letI := tm.kDecidableEq
  cases bit with
  | inl label =>
      have hlabel : cfg.val.l = some tm.main := by
        rw [hcfg]
        rfl
      change (BooleanExpression.ofBool (decide (some tm.main = label))).eval
        witness = decide (cfg.val.l = label)
      rw [BooleanExpression.eval_ofBool, hlabel]
  | inr other =>
      cases other with
      | inl state =>
          have hstate : cfg.val.var = tm.initialState := by
            rw [hcfg]
            rfl
          change (BooleanExpression.ofBool
              (decide (tm.initialState = state))).eval witness =
            decide (cfg.val.var = state)
          rw [BooleanExpression.eval_ofBool, hstate]
      | inr triple =>
          rcases triple with ⟨k, index, candidate⟩
          by_cases hk : k = tm.k₀
          · subst k
            have hslot :
                (slot tm width cfg tm.k₀ index).map
                    Subtype.val =
                  ((encodeBitPair
                    (source, List.ofFn witness)).map
                      alphabet)[index.val]? := by
              rw [slot_val, hcfg]
              simp [Turing.initList]
            have hword := wordBit_eval
              (machineInputCells tm alphabet source witnessLength)
              index.val (candidate.map Subtype.val) witness
            rw [machineInputCells_eval] at hword
            have heq :
                (((encodeBitPair
                    (source, List.ofFn witness)).map
                      alphabet)[index.val]? =
                    candidate.map Subtype.val) ↔
                  slot tm width cfg tm.k₀ index = candidate := by
              constructor
              · intro h
                apply Option.map_injective Subtype.val_injective
                exact hslot.trans h
              · intro h
                rw [← hslot, h]
            simp only [initialBitFormula, ↓reduceDIte]
            change (wordBit
              (machineInputCells tm alphabet source witnessLength)
              index.val (candidate.map Subtype.val)).eval witness =
                decide (slot tm width cfg tm.k₀ index = candidate)
            rw [hword]
            exact Bool.decide_congr heq
          · have hblank : cfg.val.stk k = [] := by
              rw [hcfg]
              simp [Turing.initList, hk]
            have hslot : slot tm width cfg k index = none := by
              apply Option.map_injective Subtype.val_injective
              rw [slot_val, hblank]
              simp
            simp only [initialBitFormula, hk, ↓reduceDIte]
            change (BooleanExpression.ofBool (decide (none = candidate))).eval
              witness = decide (slot tm width cfg k index = candidate)
            rw [BooleanExpression.eval_ofBool, hslot]

end Undec.Core.Holant.Problem.TM2InitialRowFormula
