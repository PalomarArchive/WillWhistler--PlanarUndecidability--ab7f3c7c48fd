module

public import Undec.Core.Holant.Problem.CountingTM2SymbolicMachineStep

/-!
# One-step circuits on public tableau boundaries

The symbolic interpreter uses a wider temporary stack buffer than the
public tableau row. This module restricts its output to an official
boundary bit whenever the actual next configuration again fits the
public width. Each restricted formula is compiled to an actual
sequential Boolean circuit. Its size is exactly the formula size plus
the seed gate; a uniform polynomial bound remains a separate task.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.TM2BoundaryStepCircuit

open scoped Classical
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2WorkingBufferInput
open Undec.Core.Holant.Problem.TM2SymbolicConfiguration
open Undec.Core.Holant.Problem.TM2SymbolicMachineStep
open Undec.Core.Holant.Problem.BooleanExpression

/-- Include a public row bit among the wider temporary-buffer bits. -/
def liftBit (tm : Turing.FinTM2) (width capacity : ℕ)
    (hcapacity : width ≤ capacity) :
    BitIndex tm width → BitIndex tm capacity
  | .inl label => .inl label
  | .inr (.inl state) => .inr (.inl state)
  | .inr (.inr ⟨k, index, candidate⟩) =>
      .inr (.inr ⟨k,
        ⟨index.val, lt_of_lt_of_le index.isLt hcapacity⟩,
        candidate⟩)

/-- Retyping a boundary row into the working buffer preserves every
public one-hot bit exactly. -/
theorem bits_liftBit
    (tm : Turing.FinTM2) (width capacity : ℕ)
    (hcapacity : width ≤ capacity)
    (cfg : BoundedCfg tm width)
    (bit : BitIndex tm width) :
    bits tm capacity
      (widenCfg tm width capacity hcapacity cfg)
      (liftBit tm width capacity hcapacity bit) =
    bits tm width cfg bit := by
  cases bit with
  | inl label => rfl
  | inr other =>
      cases other with
      | inl state => rfl
      | inr triple =>
          rcases triple with ⟨k, index, candidate⟩
          change decide
            (slot tm capacity
              (widenCfg tm width capacity hcapacity cfg)
              k ⟨index.val,
                lt_of_lt_of_le index.isLt hcapacity⟩ =
              candidate) =
            decide (slot tm width cfg k index = candidate)
          have hslot :
              slot tm capacity
                  (widenCfg tm width capacity hcapacity cfg)
                  k ⟨index.val,
                    lt_of_lt_of_le index.isLt hcapacity⟩ =
                slot tm width cfg k index := by
            rw [Undec.Core.Holant.Problem.TM2StackShiftCircuit.slot_eq_paddedSlots,
              Undec.Core.Holant.Problem.TM2StackShiftCircuit.slot_eq_paddedSlots,
              typedStack_widen]
            rfl
          rw [hslot]

/-- The formula for an official width-`W` next-row bit is correct
whenever the full physical instruction returns a width-`W` result. -/
theorem stepAtLabel_boundary_bit
    (tm : Turing.FinTM2) (width : ℕ)
    (label : tm.Λ)
    (cfg next : BoundedCfg tm width)
    (hnext : next.val =
      @Turing.TM2.stepAux tm.K tm.Γ tm.Λ tm.σ
        tm.kDecidableEq (tm.m label) cfg.val.var cfg.val.stk)
    (bit : BitIndex tm width) :
    ((stepAtLabel tm width label)
      (liftBit tm width (workingCapacity tm width)
        (width_le_workingCapacity tm width) bit)).eval
        (bitVector tm width cfg) =
      bits tm width next bit := by
  obtain ⟨result, hresult, hreal⟩ :=
    stepAtLabel_realizes tm width label cfg
  have hresultEq : result =
      widenCfg tm width (workingCapacity tm width)
        (width_le_workingCapacity tm width) next := by
    apply Subtype.ext
    exact hresult.trans hnext.symm
  calc
    _ = bits tm (workingCapacity tm width) result
          (liftBit tm width (workingCapacity tm width)
            (width_le_workingCapacity tm width) bit) :=
      hreal _
    _ = bits tm width next bit := by
      rw [hresultEq]
      exact bits_liftBit tm width
        (workingCapacity tm width)
        (width_le_workingCapacity tm width) next bit

/-- A real sequential circuit for one public next-row bit. -/
noncomputable def stepBitCircuit
    (tm : Turing.FinTM2) (width : ℕ)
    (label : tm.Λ) (bit : BitIndex tm width) :=
  ((stepAtLabel tm width label)
    (liftBit tm width (workingCapacity tm width)
      (width_le_workingCapacity tm width) bit)).closedCircuit

theorem stepBitCircuit_correct
    (tm : Turing.FinTM2) (width : ℕ)
    (label : tm.Λ)
    (cfg next : BoundedCfg tm width)
    (hnext : next.val =
      @Turing.TM2.stepAux tm.K tm.Γ tm.Λ tm.σ
        tm.kDecidableEq (tm.m label) cfg.val.var cfg.val.stk)
    (bit : BitIndex tm width) :
    (stepBitCircuit tm width label bit).2.eval
        (bitVector tm width cfg) =
      bits tm width next bit := by
  rw [stepBitCircuit, closedCircuit_correct]
  exact stepAtLabel_boundary_bit tm width label cfg next hnext bit

theorem stepBitCircuit_gateCount
    (tm : Turing.FinTM2) (width : ℕ)
    (label : tm.Λ) (bit : BitIndex tm width) :
    (stepBitCircuit tm width label bit).1 =
      1 + ((stepAtLabel tm width label)
        (liftBit tm width (workingCapacity tm width)
          (width_le_workingCapacity tm width) bit)).size := by
  exact closedCircuit_gateCount _

end Undec.Core.Holant.Problem.TM2BoundaryStepCircuit
