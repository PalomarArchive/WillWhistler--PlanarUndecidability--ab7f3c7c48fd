module

public import Undec.Core.Holant.Problem.CountingTM2StackShiftCircuit

/-!
# Physical push and pop on width-bounded TM2 configurations

This module connects the finite typed stack used by the Boolean code
to actual `Function.update` operations on a Mathlib TM2 configuration.
A push carries an explicit remaining-capacity premise; a pop needs no
such premise. Supported symbols and width bounds are preserved, and the
typed finite stacks obey the expected cons/tail equations.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.TM2PhysicalStackUpdate

open Undec.Core.Holant.Problem.TM2FiniteAlphabet
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2StackShiftCircuit

/-- The finite typed stack erases to the original physical stack. -/
theorem typedStack_values
    (tm : Turing.FinTM2) (width : ℕ)
    (cfg : BoundedCfg tm width) (k : tm.K) :
    (typedStack tm width cfg k).map Subtype.val =
      cfg.val.stk k := by
  simp [typedStack, List.map_map]

/-- Push one proved-reachable symbol, provided the target stack has
one unused physical cell. -/
noncomputable def pushCfg
    (tm : Turing.FinTM2) (width : ℕ)
    (cfg : BoundedCfg tm width) (target : tm.K)
    (written : ReachableStackSymbol tm target)
    (hroom : (cfg.val.stk target).length < width) :
    BoundedCfg tm width := by
  letI := tm.kDecidableEq
  let newStorage := Function.update cfg.val.stk target
    (written.val :: cfg.val.stk target)
  refine ⟨{ cfg.val with stk := newStorage }, ?_, ?_⟩
  · intro k symbol hmem
    by_cases hk : k = target
    · subst k
      simp only [newStorage, Function.update_self] at hmem
      rcases List.mem_cons.mp hmem with hwritten | hold
      · subst symbol
        exact written.property
      · exact cfg.property.1 target symbol hold
    · have hold : symbol ∈ cfg.val.stk k := by
        simpa [newStorage, hk] using hmem
      exact cfg.property.1 k symbol hold
  · intro k
    by_cases hk : k = target
    · subst k
      simp only [newStorage, Function.update_self,
        List.length_cons]
      omega
    · simpa [newStorage, hk] using cfg.property.2 k

/-- Pop the top symbol from one physical stack. -/
noncomputable def popCfg
    (tm : Turing.FinTM2) (width : ℕ)
    (cfg : BoundedCfg tm width) (target : tm.K) :
    BoundedCfg tm width := by
  letI := tm.kDecidableEq
  let newStorage := Function.update cfg.val.stk target
    (cfg.val.stk target).tail
  refine ⟨{ cfg.val with stk := newStorage }, ?_, ?_⟩
  · intro k symbol hmem
    by_cases hk : k = target
    · subst k
      simp only [newStorage, Function.update_self] at hmem
      exact cfg.property.1 target symbol
        (List.mem_of_mem_tail hmem)
    · have hold : symbol ∈ cfg.val.stk k := by
        simpa [newStorage, hk] using hmem
      exact cfg.property.1 k symbol hold
  · intro k
    by_cases hk : k = target
    · subst k
      simp only [newStorage, Function.update_self]
      have htail : (cfg.val.stk target).tail.length ≤
          (cfg.val.stk target).length := by simp
      exact htail.trans (cfg.property.2 target)
    · simpa [newStorage, hk] using cfg.property.2 k

/-- The finite stack after a physical push is exactly cons of the
written reachable symbol and the old finite stack. -/
theorem typedStack_push
    (tm : Turing.FinTM2) (width : ℕ)
    (cfg : BoundedCfg tm width) (target : tm.K)
    (written : ReachableStackSymbol tm target)
    (hroom : (cfg.val.stk target).length < width) :
    typedStack tm width
        (pushCfg tm width cfg target written hroom) target =
      written :: typedStack tm width cfg target := by
  apply (List.map_injective_iff.mpr Subtype.val_injective)
  rw [typedStack_values, List.map_cons, typedStack_values]
  simp [pushCfg]

/-- The finite stack after a physical pop is exactly the old tail. -/
theorem typedStack_pop
    (tm : Turing.FinTM2) (width : ℕ)
    (cfg : BoundedCfg tm width) (target : tm.K) :
    typedStack tm width (popCfg tm width cfg target) target =
      (typedStack tm width cfg target).tail := by
  apply (List.map_injective_iff.mpr Subtype.val_injective)
  rw [typedStack_values, List.map_tail, typedStack_values]
  simp [popCfg]

/-- A physical push leaves all other finite stacks unchanged. -/
theorem typedStack_push_other
    (tm : Turing.FinTM2) (width : ℕ)
    (cfg : BoundedCfg tm width) (target k : tm.K)
    (written : ReachableStackSymbol tm target)
    (hroom : (cfg.val.stk target).length < width)
    (hk : k ≠ target) :
    typedStack tm width
        (pushCfg tm width cfg target written hroom) k =
      typedStack tm width cfg k := by
  apply (List.map_injective_iff.mpr Subtype.val_injective)
  rw [typedStack_values, typedStack_values]
  simp [pushCfg, hk]

/-- A physical pop leaves all other finite stacks unchanged. -/
theorem typedStack_pop_other
    (tm : Turing.FinTM2) (width : ℕ)
    (cfg : BoundedCfg tm width) (target k : tm.K)
    (hk : k ≠ target) :
    typedStack tm width (popCfg tm width cfg target) k =
      typedStack tm width cfg k := by
  apply (List.map_injective_iff.mpr Subtype.val_injective)
  rw [typedStack_values, typedStack_values]
  simp [popCfg, hk]

/-- The compiled push-slot expression computes the actual output bit
of the bounded physical push. -/
theorem pushSlotBit_eval_pushCfg
    (tm : Turing.FinTM2) (width : ℕ)
    (cfg : BoundedCfg tm width) (target : tm.K)
    (written : ReachableStackSymbol tm target)
    (hroom : (cfg.val.stk target).length < width)
    (index : Fin width)
    (candidate : Option (ReachableStackSymbol tm target)) :
    (pushSlotBit tm width target written index candidate).eval
        (bitVector tm width cfg) =
      bitVector tm width
        (pushCfg tm width cfg target written hroom)
        (stackWire tm width target index candidate) := by
  rw [pushSlotBit_eval, stackWire_oneHot,
    slot_eq_paddedSlots, typedStack_push]

/-- The compiled pop-slot expression computes the actual output bit
of the bounded physical pop. -/
theorem popSlotBit_eval_popCfg
    (tm : Turing.FinTM2) (width : ℕ)
    (cfg : BoundedCfg tm width) (target : tm.K)
    (index : Fin width)
    (candidate : Option (ReachableStackSymbol tm target)) :
    (popSlotBit tm width target index candidate).eval
        (bitVector tm width cfg) =
      bitVector tm width (popCfg tm width cfg target)
        (stackWire tm width target index candidate) := by
  rw [popSlotBit_eval, stackWire_oneHot,
    slot_eq_paddedSlots, typedStack_pop]

/-- An actual two-gate sequential circuit computes one bit of the
physical pushed stack. -/
theorem pushSlotCircuit_correct
    (tm : Turing.FinTM2) (width : ℕ)
    (cfg : BoundedCfg tm width) (target : tm.K)
    (written : ReachableStackSymbol tm target)
    (hroom : (cfg.val.stk target).length < width)
    (index : Fin width)
    (candidate : Option (ReachableStackSymbol tm target)) :
    (pushSlotBit tm width target written index candidate).closedCircuit.2.eval
        (bitVector tm width cfg) =
      bitVector tm width
        (pushCfg tm width cfg target written hroom)
        (stackWire tm width target index candidate) := by
  rw [Undec.Core.Holant.Problem.BooleanExpression.closedCircuit_correct]
  exact pushSlotBit_eval_pushCfg tm width cfg target written
    hroom index candidate

/-- An actual two-gate sequential circuit computes one bit of the
physical popped stack. -/
theorem popSlotCircuit_correct
    (tm : Turing.FinTM2) (width : ℕ)
    (cfg : BoundedCfg tm width) (target : tm.K)
    (index : Fin width)
    (candidate : Option (ReachableStackSymbol tm target)) :
    (popSlotBit tm width target index candidate).closedCircuit.2.eval
        (bitVector tm width cfg) =
      bitVector tm width (popCfg tm width cfg target)
        (stackWire tm width target index candidate) := by
  rw [Undec.Core.Holant.Problem.BooleanExpression.closedCircuit_correct]
  exact popSlotBit_eval_popCfg tm width cfg target index candidate

end Undec.Core.Holant.Problem.TM2PhysicalStackUpdate
