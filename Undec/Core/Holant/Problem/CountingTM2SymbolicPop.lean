module

public import Undec.Core.Holant.Problem.CountingTM2SymbolicPeek

/-!
# Symbolic physical TM2 pop

Mathlib TM2 `pop` reads the old stack top when updating its internal
state, then removes that top element. The symbolic circuit follows the
same order: a two-field finite lookup for the old state/top and a
one-cell upward shift for each target stack bit. The last output cell
is blank because the old physical stack fits within the buffer.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.TM2SymbolicPop

open scoped Classical
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2StackShiftCircuit
open Undec.Core.Holant.Problem.TM2PhysicalStackUpdate
open Undec.Core.Holant.Problem.TM2SymbolicConfiguration
open Undec.Core.Holant.Problem.TM2SymbolicPeek
open Undec.Core.Holant.Problem.BooleanExpression
open Undec.Core.Holant.Problem.BooleanStackShiftCircuit

/-- Actual physical configuration after popping one stack and updating
the state from the *old* top. -/
noncomputable def popReadCfg
    (tm : Turing.FinTM2) (capacity : ℕ)
    (cfg : BoundedCfg tm capacity) (target : tm.K)
    (read : tm.σ → Option (tm.Γ target) → tm.σ) :
    BoundedCfg tm capacity :=
  loadCfg tm capacity (popCfg tm capacity cfg target)
    (fun state => read state (cfg.val.stk target).head?)

/-- Symbolic state lookup and upward stack-cell shift. -/
noncomputable def pop
    (tm : Turing.FinTM2) (capacity inputs : ℕ)
    (hpositive : 0 < capacity)
    (symbolic : SymbolicCfg tm capacity inputs)
    (target : tm.K)
    (read : tm.σ → Option (tm.Γ target) → tm.σ) :
    SymbolicCfg tm capacity inputs := by
  letI : Fintype tm.σ := tm.σFin
  letI : Fintype (ReachableStackSymbol tm target) :=
    reachableStackSymbolFintype tm target
  intro bit
  cases bit with
  | inl label => exact symbolic (.inl label)
  | inr other =>
      cases other with
      | inl state =>
          exact symbolicLookupPair (finiteRead tm target read)
            state (stateSignal symbolic)
            (topSignal symbolic hpositive target)
      | inr triple =>
          rcases triple with ⟨k, index, candidate⟩
          by_cases hk : k = target
          · subst k
            if hnext : index.val + 1 < capacity then
              exact symbolic (.inr (.inr
                ⟨target, ⟨index.val + 1, hnext⟩, candidate⟩))
            else
              exact if none = candidate then .trueExpr
                else .falseExpr
          · exact symbolic (.inr (.inr ⟨k, index, candidate⟩))

theorem pop_realizes
    (tm : Turing.FinTM2) (capacity inputs : ℕ)
    (hpositive : 0 < capacity)
    (symbolic : SymbolicCfg tm capacity inputs)
    (cfg : BoundedCfg tm capacity)
    (input : Fin inputs → Bool)
    (hreal : Realizes tm capacity inputs symbolic cfg input)
    (target : tm.K)
    (read : tm.σ → Option (tm.Γ target) → tm.σ) :
    Realizes tm capacity inputs
      (pop tm capacity inputs hpositive symbolic target read)
      (popReadCfg tm capacity cfg target read) input := by
  letI : Fintype tm.σ := tm.σFin
  letI : Fintype (ReachableStackSymbol tm target) :=
    reachableStackSymbolFintype tm target
  intro bit
  cases bit with
  | inl label =>
      change (symbolic (.inl label)).eval input =
        bits tm capacity (popReadCfg tm capacity cfg target read)
          (.inl label)
      calc
        _ = bits tm capacity cfg (.inl label) := hreal (.inl label)
        _ = _ := by rfl
  | inr other =>
      cases other with
      | inl state =>
          have hlookup := symbolicLookupPair_eval
            (finiteRead tm target read) state
            (stateSignal symbolic)
            (topSignal symbolic hpositive target)
            cfg.val.var (slot tm capacity cfg target
              ⟨0, hpositive⟩) input
            (stateSignal_oneHot hreal)
            (topSignal_oneHot hreal hpositive target)
          change
            (symbolicLookupPair (finiteRead tm target read)
              state (stateSignal symbolic)
              (topSignal symbolic hpositive target)).eval input =
            bits tm capacity (popReadCfg tm capacity cfg target read)
              (.inr (.inl state))
          calc
            _ = decide (finiteRead tm target read
                  (cfg.val.var,
                    slot tm capacity cfg target
                      ⟨0, hpositive⟩) = state) := hlookup
            _ = _ := by
              rw [finiteRead, slot_zero_val_eq_head]
              rfl
      | inr triple =>
          rcases triple with ⟨k, index, candidate⟩
          by_cases hk : k = target
          · subst k
            by_cases hnext : index.val + 1 < capacity
            · have hslot :
                  slot tm capacity
                    (popReadCfg tm capacity cfg target read)
                    target index =
                    slot tm capacity cfg target
                      ⟨index.val + 1, hnext⟩ := by
                rw [slot_eq_paddedSlots, slot_eq_paddedSlots]
                simp only [popReadCfg]
                rw [
                  typedStack_loadCfg, typedStack_pop]
                change
                  ((typedStack tm capacity cfg target).tail[index.val]?) =
                    (typedStack tm capacity cfg target)[index.val + 1]?
                cases h : typedStack tm capacity cfg target <;> simp
              simp only [pop, hnext]
              change
                (symbolic (.inr (.inr
                  ⟨target, ⟨index.val + 1, hnext⟩,
                    candidate⟩))).eval input =
                bits tm capacity
                  (popReadCfg tm capacity cfg target read)
                  (.inr (.inr ⟨target, index, candidate⟩))
              calc
                _ = bits tm capacity cfg
                      (.inr (.inr
                        ⟨target, ⟨index.val + 1, hnext⟩,
                          candidate⟩)) :=
                  hreal (.inr (.inr
                    ⟨target, ⟨index.val + 1, hnext⟩, candidate⟩))
                _ = _ := by
                  change decide (slot tm capacity cfg target
                    ⟨index.val + 1, hnext⟩ = candidate) =
                    decide (slot tm capacity
                      (popReadCfg tm capacity cfg target read)
                      target index = candidate)
                  rw [hslot]
            · have hblank :
                  slot tm capacity
                    (popReadCfg tm capacity cfg target read)
                    target index = none := by
                rw [slot_eq_paddedSlots]
                simp only [popReadCfg]
                rw [typedStack_loadCfg,
                  typedStack_pop]
                have hlength := typedStack_length tm capacity cfg target
                have hbound := cfg.property.2 target
                have hnextLength :
                    (typedStack tm capacity cfg target).length ≤
                      index.val + 1 := by omega
                have hshift :
                    (typedStack tm capacity cfg target).tail[index.val]? =
                      (typedStack tm capacity cfg target)[index.val + 1]? := by
                  cases h : typedStack tm capacity cfg target <;> simp
                change
                  (typedStack tm capacity cfg target).tail[index.val]? =
                    none
                rw [hshift]
                exact List.getElem?_eq_none hnextLength
              by_cases hvalue : none = candidate
              · simp only [pop, hnext, hvalue]
                change (BooleanExpression.trueExpr :
                  BooleanExpression inputs).eval input =
                  bits tm capacity
                    (popReadCfg tm capacity cfg target read)
                    (.inr (.inr ⟨target, index, candidate⟩))
                change true = decide (slot tm capacity
                  (popReadCfg tm capacity cfg target read)
                  target index = candidate)
                rw [hblank]
                simp [hvalue]
              · simp only [pop, hnext, hvalue]
                change (BooleanExpression.falseExpr :
                  BooleanExpression inputs).eval input =
                  bits tm capacity
                    (popReadCfg tm capacity cfg target read)
                    (.inr (.inr ⟨target, index, candidate⟩))
                change false = decide (slot tm capacity
                  (popReadCfg tm capacity cfg target read)
                  target index = candidate)
                rw [hblank]
                simp [hvalue]
          · simp only [pop, hk]
            change
              (symbolic (.inr (.inr
                ⟨k, index, candidate⟩))).eval input =
              bits tm capacity
                (popReadCfg tm capacity cfg target read)
                (.inr (.inr ⟨k, index, candidate⟩))
            calc
              _ = bits tm capacity cfg
                    (.inr (.inr ⟨k, index, candidate⟩)) :=
                hreal (.inr (.inr ⟨k, index, candidate⟩))
              _ = _ := by
                have hstack :
                    typedStack tm capacity
                        (popReadCfg tm capacity cfg target read) k =
                      typedStack tm capacity cfg k := by
                  simp only [popReadCfg]
                  rw [typedStack_loadCfg]
                  exact typedStack_pop_other tm capacity cfg
                    target k hk
                have hslot :
                    slot tm capacity cfg k index =
                      slot tm capacity
                        (popReadCfg tm capacity cfg target read)
                        k index := by
                  rw [slot_eq_paddedSlots, slot_eq_paddedSlots,
                    hstack]
                change decide (slot tm capacity cfg k index =
                  candidate) =
                  decide (slot tm capacity
                    (popReadCfg tm capacity cfg target read)
                    k index = candidate)
                rw [hslot]

end Undec.Core.Holant.Problem.TM2SymbolicPop
