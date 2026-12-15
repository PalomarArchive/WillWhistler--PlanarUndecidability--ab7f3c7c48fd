module

public import Undec.Core.Holant.Problem.CountingTM2StatementBuffer

/-!
# Extending a TM2 tableau row into a temporary working buffer

The public tableau encodes only step-boundary width W. A statement
interpreter may need a larger temporary buffer. Existing stack cells
are read from the public W-cell input vector, and all additional cells
are fixed blanks. Each enlarged input bit is therefore a constant or
one public wire, so the temporary buffer does not expand the public
certificate or require a new input encoding.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.TM2WorkingBufferInput

open scoped Classical
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2StackShiftCircuit
open Undec.Core.Holant.Problem.BooleanExpression

/-- Regard a W-bounded physical configuration as one with a larger
working capacity. Its physical contents are identical. -/
def widenCfg
    (tm : Turing.FinTM2) (width capacity : ℕ)
    (hcapacity : width ≤ capacity)
    (cfg : BoundedCfg tm width) : BoundedCfg tm capacity :=
  ⟨cfg.val, cfg.property.1,
    fun k => (cfg.property.2 k).trans hcapacity⟩

/-- Retyping the same physical stack at a larger capacity leaves the
finite symbol list unchanged. -/
theorem typedStack_widen
    (tm : Turing.FinTM2) (width capacity : ℕ)
    (hcapacity : width ≤ capacity)
    (cfg : BoundedCfg tm width) (k : tm.K) :
    typedStack tm capacity (widenCfg tm width capacity hcapacity cfg) k =
      typedStack tm width cfg k := by
  apply (List.map_injective_iff.mpr Subtype.val_injective)
  rw [Undec.Core.Holant.Problem.TM2PhysicalStackUpdate.typedStack_values,
    Undec.Core.Holant.Problem.TM2PhysicalStackUpdate.typedStack_values]
  rfl

/-- One Boolean expression for a larger buffer cell, using the
original public W-cell vector as its only input. -/
noncomputable def extendedStackBit
    (tm : Turing.FinTM2) (width capacity : ℕ)
    (k : tm.K) (index : Fin capacity)
    (candidate : Option (ReachableStackSymbol tm k)) :
    BooleanExpression
      (@Fintype.card (BitIndex tm width)
        (bitIndexFintype tm width)) :=
  if h : index.val < width then
    .input (stackWire tm width k ⟨index.val, h⟩ candidate)
  else if none = candidate then .trueExpr else .falseExpr

theorem extendedStackBit_size
    (tm : Turing.FinTM2) (width capacity : ℕ)
    (k : tm.K) (index : Fin capacity)
    (candidate : Option (ReachableStackSymbol tm k)) :
    (extendedStackBit tm width capacity k index candidate).size =
      1 := by
  by_cases hindex : index.val < width
  · simp [extendedStackBit, hindex, BooleanExpression.size]
  · by_cases hvalue : none = candidate <;>
      simp [extendedStackBit, hindex, hvalue,
        BooleanExpression.size]

/-- The expression evaluates to the corresponding bit of the same
physical configuration in the enlarged working-buffer code. -/
theorem extendedStackBit_eval
    (tm : Turing.FinTM2) (width capacity : ℕ)
    (hcapacity : width ≤ capacity)
    (cfg : BoundedCfg tm width)
    (k : tm.K) (index : Fin capacity)
    (candidate : Option (ReachableStackSymbol tm k)) :
    (extendedStackBit tm width capacity k index candidate).eval
        (bitVector tm width cfg) =
      bitVector tm capacity
        (widenCfg tm width capacity hcapacity cfg)
        (stackWire tm capacity k index candidate) := by
  by_cases hindex : index.val < width
  · have hslot :
        slot tm width cfg k ⟨index.val, hindex⟩ =
          slot tm capacity
            (widenCfg tm width capacity hcapacity cfg) k index := by
        rw [slot_eq_paddedSlots, slot_eq_paddedSlots,
          typedStack_widen]
        rfl
    simp [extendedStackBit, hindex, BooleanExpression.eval,
      stackWire_oneHot, hslot]
  · have hblank :
        slot tm capacity
          (widenCfg tm width capacity hcapacity cfg) k index =
            none := by
        rw [slot_eq_paddedSlots, typedStack_widen]
        exact List.getElem?_eq_none (by
          rw [typedStack_length]
          have := cfg.property.2 k
          omega)
    by_cases hvalue : none = candidate <;>
      simp [extendedStackBit, hindex, hvalue,
        BooleanExpression.eval, stackWire_oneHot, hblank]

/-- Each enlarged stack-cell input bit compiles to two gates including
the seed, independently of W and the temporary capacity. -/
theorem extendedStackBit_gateCount
    (tm : Turing.FinTM2) (width capacity : ℕ)
    (k : tm.K) (index : Fin capacity)
    (candidate : Option (ReachableStackSymbol tm k)) :
    (extendedStackBit tm width capacity k index candidate).closedCircuit.1 =
      2 := by
  rw [closedCircuit_gateCount, extendedStackBit_size]

end Undec.Core.Holant.Problem.TM2WorkingBufferInput
