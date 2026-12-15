module

public import Undec.Core.Holant.Problem.CountingTM2FiniteControlCircuit
public import Undec.Core.Holant.Problem.CountingBooleanStackShiftCircuit

/-!
# Stack-shift circuits on actual bounded TM2 configuration codes

The supported physical stack is retyped over its finite reachable
alphabet. Its optional slots coincide with the slots in the fixed-width
Boolean code. Hence the generic constant-size push/pop expressions
apply directly to actual TM2 configuration input bits.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.TM2StackShiftCircuit

open scoped Classical
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2FiniteControlCircuit
open Undec.Core.Holant.Problem.BooleanStackShiftCircuit
open Undec.Core.Holant.Problem.BooleanExpression

/-- Physical symbols, with proofs that they belong to the fixed
machine's finite reachable alphabet. -/
def typedStack
    (tm : Turing.FinTM2) (width : ℕ)
    (cfg : BoundedCfg tm width) (k : tm.K) :
    List (ReachableStackSymbol tm k) :=
  (cfg.val.stk k).attach.map
    (fun symbol =>
      ⟨symbol.val,
        cfg.property.1 k symbol.val symbol.property⟩)

@[simp]
theorem typedStack_length
    (tm : Turing.FinTM2) (width : ℕ)
    (cfg : BoundedCfg tm width) (k : tm.K) :
    (typedStack tm width cfg k).length =
      (cfg.val.stk k).length := by
  simp [typedStack]

theorem slot_eq_paddedSlots
    (tm : Turing.FinTM2) (width : ℕ)
    (cfg : BoundedCfg tm width)
    (k : tm.K) (index : Fin width) :
    slot tm width cfg k index =
      paddedSlots width (typedStack tm width cfg k) index := by
  simp [slot, typedStack, paddedSlots, List.getElem?_map]

/-- Standard Boolean wire for one candidate value of one physical
stack slot. -/
noncomputable def stackWire
    (tm : Turing.FinTM2) (width : ℕ) (k : tm.K)
    (index : Fin width)
    (candidate : Option (ReachableStackSymbol tm k)) :
    Fin (@Fintype.card (BitIndex tm width)
      (bitIndexFintype tm width)) :=
  wire tm width (.inr (.inr ⟨k, index, candidate⟩))

theorem stackWire_oneHot
    (tm : Turing.FinTM2) (width : ℕ)
    (cfg : BoundedCfg tm width) (k : tm.K)
    (index : Fin width)
    (candidate : Option (ReachableStackSymbol tm k)) :
    bitVector tm width cfg
        (stackWire tm width k index candidate) =
      decide (slot tm width cfg k index = candidate) := by
  simpa [stackWire, bits] using
    (bitVector_wire tm width cfg
      (Sum.inr (Sum.inr ⟨k, index, candidate⟩) :
        BitIndex tm width))

/-- Expression for the bit at one slot after pushing a reachable
symbol onto a physical stack. -/
noncomputable def pushSlotBit
    (tm : Turing.FinTM2) (width : ℕ) (k : tm.K)
    (written : ReachableStackSymbol tm k)
    (index : Fin width)
    (candidate : Option (ReachableStackSymbol tm k)) :
    BooleanExpression
      (@Fintype.card (BitIndex tm width)
        (bitIndexFintype tm width)) :=
  pushBit (stackWire tm width k) written index candidate

theorem pushSlotBit_eval
    (tm : Turing.FinTM2) (width : ℕ)
    (cfg : BoundedCfg tm width) (k : tm.K)
    (written : ReachableStackSymbol tm k)
    (index : Fin width)
    (candidate : Option (ReachableStackSymbol tm k)) :
    (pushSlotBit tm width k written index candidate).eval
        (bitVector tm width cfg) =
      decide (paddedSlots width
        (written :: typedStack tm width cfg k) index = candidate) := by
  apply pushBit_eval (stackWire tm width k)
    (typedStack tm width cfg k) written index candidate
    (bitVector tm width cfg)
  intro oldSlot oldValue
  rw [stackWire_oneHot, slot_eq_paddedSlots]

/-- Expression for the bit at one slot after popping a physical stack.
The bounded-configuration proof supplies the required width premise. -/
noncomputable def popSlotBit
    (tm : Turing.FinTM2) (width : ℕ) (k : tm.K)
    (index : Fin width)
    (candidate : Option (ReachableStackSymbol tm k)) :
    BooleanExpression
      (@Fintype.card (BitIndex tm width)
        (bitIndexFintype tm width)) :=
  popBit (stackWire tm width k) index candidate

theorem popSlotBit_eval
    (tm : Turing.FinTM2) (width : ℕ)
    (cfg : BoundedCfg tm width) (k : tm.K)
    (index : Fin width)
    (candidate : Option (ReachableStackSymbol tm k)) :
    (popSlotBit tm width k index candidate).eval
        (bitVector tm width cfg) =
      decide (paddedSlots width
        (typedStack tm width cfg k).tail index = candidate) := by
  apply popBit_eval (stackWire tm width k)
    (typedStack tm width cfg k)
    (by rw [typedStack_length]; exact cfg.property.2 k)
    index candidate (bitVector tm width cfg)
  intro oldSlot oldValue
  rw [stackWire_oneHot, slot_eq_paddedSlots]

/-- Each specialized stack output bit remains one node; the complete
standalone circuit therefore has exactly two gates. -/
theorem pushSlotBit_gateCount
    (tm : Turing.FinTM2) (width : ℕ) (k : tm.K)
    (written : ReachableStackSymbol tm k)
    (index : Fin width)
    (candidate : Option (ReachableStackSymbol tm k)) :
    (pushSlotBit tm width k written index candidate).closedCircuit.1 =
      2 := by
  exact pushBit_circuit_gateCount (stackWire tm width k)
    written index candidate

theorem popSlotBit_gateCount
    (tm : Turing.FinTM2) (width : ℕ) (k : tm.K)
    (index : Fin width)
    (candidate : Option (ReachableStackSymbol tm k)) :
    (popSlotBit tm width k index candidate).closedCircuit.1 =
      2 := by
  exact popBit_circuit_gateCount (stackWire tm width k)
    index candidate

end Undec.Core.Holant.Problem.TM2StackShiftCircuit
