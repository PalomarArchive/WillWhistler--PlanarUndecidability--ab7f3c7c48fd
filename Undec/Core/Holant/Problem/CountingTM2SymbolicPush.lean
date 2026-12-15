module

public import Undec.Core.Holant.Problem.CountingTM2SymbolicControl

/-!
# Symbolic physical TM2 push

The first output cell is a finite symbolic lookup of the write function
on the internal state. Later cells copy their preceding symbolic input
slot. A written-symbol resource certifies that every output is in the
machine's reachable finite alphabet. The physical push requires one
free cell in the temporary working buffer.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.TM2SymbolicPush

open scoped Classical
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2StackShiftCircuit
open Undec.Core.Holant.Problem.TM2PhysicalStackUpdate
open Undec.Core.Holant.Problem.TM2SymbolicConfiguration
open Undec.Core.Holant.Problem.BooleanStackShiftCircuit
open Undec.Core.Holant.Problem.BooleanExpression

/-- Symbolic update of one target stack by a state-dependent push. -/
noncomputable def push
    (tm : Turing.FinTM2) (capacity inputs : ℕ)
    (symbolic : SymbolicCfg tm capacity inputs)
    (target : tm.K)
    (write : tm.σ → ReachableStackSymbol tm target) :
    SymbolicCfg tm capacity inputs := by
  letI : Fintype tm.σ := tm.σFin
  intro bit
  cases bit with
  | inl label => exact symbolic (.inl label)
  | inr other =>
      cases other with
      | inl state => exact symbolic (.inr (.inl state))
      | inr triple =>
          rcases triple with ⟨k, index, candidate⟩
          by_cases hk : k = target
          · subst k
            by_cases hzero : index.val = 0
            · exact symbolicLookup
                (fun state => some (write state)) candidate
                (stateSignal symbolic)
            · exact symbolic (.inr (.inr
                ⟨target, ⟨index.val - 1, by omega⟩, candidate⟩))
          · exact symbolic (.inr (.inr ⟨k, index, candidate⟩))

/-- The symbolic push agrees with the actual physical push on every
bit of the bounded configuration code. -/
theorem push_realizes
    (tm : Turing.FinTM2) (capacity inputs : ℕ)
    (symbolic : SymbolicCfg tm capacity inputs)
    (cfg : BoundedCfg tm capacity)
    (input : Fin inputs → Bool)
    (hreal : Realizes tm capacity inputs symbolic cfg input)
    (target : tm.K)
    (write : tm.σ → ReachableStackSymbol tm target)
    (hroom : (cfg.val.stk target).length < capacity) :
    Realizes tm capacity inputs
      (push tm capacity inputs symbolic target write)
      (pushCfg tm capacity cfg target (write cfg.val.var) hroom)
      input := by
  letI : Fintype tm.σ := tm.σFin
  intro bit
  cases bit with
  | inl label =>
      change (symbolic (.inl label)).eval input =
        bits tm capacity
          (pushCfg tm capacity cfg target (write cfg.val.var) hroom)
          (.inl label)
      calc
        _ = bits tm capacity cfg (.inl label) := hreal (.inl label)
        _ = _ := by rfl
  | inr other =>
      cases other with
      | inl state =>
          change (symbolic (.inr (.inl state))).eval input =
            bits tm capacity
              (pushCfg tm capacity cfg target
                (write cfg.val.var) hroom)
              (.inr (.inl state))
          calc
            _ = bits tm capacity cfg (.inr (.inl state)) :=
              hreal (.inr (.inl state))
            _ = _ := by rfl
      | inr triple =>
          rcases triple with ⟨k, index, candidate⟩
          by_cases hk : k = target
          · subst k
            by_cases hzero : index.val = 0
            · have hlookup := symbolicLookup_eval
                (fun state => some (write state)) candidate
                (stateSignal symbolic) cfg.val.var input
                (stateSignal_oneHot hreal)
              have hslot :
                  slot tm capacity
                    (pushCfg tm capacity cfg target
                      (write cfg.val.var) hroom)
                    target index = some (write cfg.val.var) := by
                rw [slot_eq_paddedSlots,
                  typedStack_push]
                simp [paddedSlots, hzero]
              simp only [push, hzero]
              change
                (symbolicLookup
                  (fun state => some (write state)) candidate
                  (stateSignal symbolic)).eval input =
                bits tm capacity
                  (pushCfg tm capacity cfg target
                    (write cfg.val.var) hroom)
                  (.inr (.inr ⟨target, index, candidate⟩))
              calc
                _ = decide (some (write cfg.val.var) = candidate) :=
                  hlookup
                _ = _ := by
                  change decide (some (write cfg.val.var) =
                    candidate) =
                    decide (slot tm capacity
                      (pushCfg tm capacity cfg target
                        (write cfg.val.var) hroom)
                      target index = candidate)
                  rw [hslot]
            · have hprev : index.val - 1 < capacity := by omega
              have hslot :
                  slot tm capacity
                    (pushCfg tm capacity cfg target
                      (write cfg.val.var) hroom)
                    target index =
                    slot tm capacity cfg target
                      ⟨index.val - 1, hprev⟩ := by
                rw [slot_eq_paddedSlots, slot_eq_paddedSlots,
                  typedStack_push]
                change
                  ((write cfg.val.var ::
                    typedStack tm capacity cfg target)[index.val]?) =
                    (typedStack tm capacity cfg target)[index.val - 1]?
                cases hval : index.val with
                | zero => exact False.elim (hzero hval)
                | succ n => simp
              simp only [push, hzero]
              change
                (symbolic (.inr (.inr
                  ⟨target, ⟨index.val - 1, hprev⟩,
                    candidate⟩))).eval input =
                bits tm capacity
                  (pushCfg tm capacity cfg target
                    (write cfg.val.var) hroom)
                  (.inr (.inr ⟨target, index, candidate⟩))
              calc
                _ = bits tm capacity cfg
                      (.inr (.inr
                        ⟨target, ⟨index.val - 1, hprev⟩,
                          candidate⟩)) :=
                  hreal (.inr (.inr
                    ⟨target, ⟨index.val - 1, hprev⟩, candidate⟩))
                _ = _ := by
                  change decide (slot tm capacity cfg target
                    ⟨index.val - 1, hprev⟩ = candidate) =
                    decide (slot tm capacity
                      (pushCfg tm capacity cfg target
                        (write cfg.val.var) hroom)
                      target index = candidate)
                  rw [hslot]
          · simp only [push, hk]
            change
              (symbolic (.inr (.inr
                ⟨k, index, candidate⟩))).eval input =
              bits tm capacity
                (pushCfg tm capacity cfg target
                  (write cfg.val.var) hroom)
                (.inr (.inr ⟨k, index, candidate⟩))
            calc
              _ = bits tm capacity cfg
                    (.inr (.inr ⟨k, index, candidate⟩)) :=
                hreal (.inr (.inr ⟨k, index, candidate⟩))
              _ = _ := by
                have hstack := typedStack_push_other tm capacity cfg
                  target k (write cfg.val.var) hroom hk
                have hslot :
                    slot tm capacity cfg k index =
                      slot tm capacity
                        (pushCfg tm capacity cfg target
                          (write cfg.val.var) hroom) k index := by
                  rw [slot_eq_paddedSlots, slot_eq_paddedSlots,
                    hstack]
                change decide (slot tm capacity cfg k index =
                  candidate) =
                  decide (slot tm capacity
                    (pushCfg tm capacity cfg target
                      (write cfg.val.var) hroom) k index =
                        candidate)
                rw [hslot]

end Undec.Core.Holant.Problem.TM2SymbolicPush
