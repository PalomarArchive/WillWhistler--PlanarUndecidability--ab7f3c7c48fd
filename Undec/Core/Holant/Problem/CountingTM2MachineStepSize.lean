module

public import Undec.Core.Holant.Problem.CountingTM2SymbolicStatementSize

/-!
# Fixed-machine gate bound for one public tableau transition

Every initial working-buffer coordinate is one public input wire or a
Boolean constant. A fixed statement therefore has a constant output
formula-size bound. Taking the maximum over the machine's finite label
set gives a single constant for all output bits and public widths.
Combined with the linear public row-bit count, this gives a linear
budget for the separate per-bit circuits at one transition.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.TM2MachineStepSize

open scoped Classical
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2WorkingBufferInput
open Undec.Core.Holant.Problem.TM2SymbolicConfiguration
open Undec.Core.Holant.Problem.TM2SymbolicMachineStep
open Undec.Core.Holant.Problem.TM2SymbolicStatementSize
open Undec.Core.Holant.Problem.TM2SymbolicSizePrimitives
open Undec.Core.Holant.Problem.TM2BoundaryStepCircuit
open Undec.Core.Holant.Problem.BooleanExpression

/-- No starting Boolean coordinate contains a lookup or gate tree. -/
theorem fromPublicRow_size
    (tm : Turing.FinTM2) (width capacity : ℕ) :
    SizeLe tm capacity
      (@Fintype.card (BitIndex tm width)
        (bitIndexFintype tm width))
      1 (fromPublicRow tm width capacity) := by
  intro bit
  cases bit with
  | inl label =>
      change (BooleanExpression.input
        (Undec.Core.Holant.Problem.TM2FiniteControlCircuit.wire
          tm width (.inl label))).size ≤ 1
      rfl
  | inr other =>
      cases other with
      | inl state =>
          change (BooleanExpression.input
            (Undec.Core.Holant.Problem.TM2FiniteControlCircuit.wire
              tm width (.inr (.inl state)))).size ≤ 1
          rfl
      | inr triple =>
          rcases triple with ⟨k, index, candidate⟩
          change (extendedStackBit tm width capacity
            k index candidate).size ≤ 1
          rw [extendedStackBit_size]

theorem stepAtLabel_size
    (tm : Turing.FinTM2) (width : ℕ)
    (label : tm.Λ) :
    SizeLe tm (workingCapacity tm width)
      (@Fintype.card (BitIndex tm width)
        (bitIndexFintype tm width))
      (stmtBound tm (tm.m label) 1)
      (stepAtLabel tm width label) := by
  exact simulate_size_le tm (workingCapacity tm width)
    (@Fintype.card (BitIndex tm width)
      (bitIndexFintype tm width))
    (workingCapacity_positive tm width)
    (tm.m label) (label_written_reachable tm label)
    (fromPublicRow tm width (workingCapacity tm width)) 1
    (fromPublicRow_size tm width (workingCapacity tm width))

/-- A machine-dependent constant upper-bounding every one-step
output formula, independent of row width. -/
noncomputable def machineFormulaBound
    (tm : Turing.FinTM2) : ℕ := by
  letI : Fintype tm.Λ := tm.ΛFin
  exact (Finset.univ : Finset tm.Λ).sup
    (fun label => stmtBound tm (tm.m label) 1)

theorem stmtBound_le_machineFormulaBound
    (tm : Turing.FinTM2) (label : tm.Λ) :
    stmtBound tm (tm.m label) 1 ≤
      machineFormulaBound tm := by
  letI : Fintype tm.Λ := tm.ΛFin
  change stmtBound tm (tm.m label) 1 ≤
    (Finset.univ : Finset tm.Λ).sup
      (fun index => stmtBound tm (tm.m index) 1)
  exact Finset.le_sup
    (f := fun index : tm.Λ => stmtBound tm (tm.m index) 1)
    (Finset.mem_univ label)

/-- Every separate next-bit circuit has a fixed gate budget. -/
theorem stepBitCircuit_gateCount_le
    (tm : Turing.FinTM2) (width : ℕ)
    (label : tm.Λ) (bit : BitIndex tm width) :
    (stepBitCircuit tm width label bit).1 ≤
      1 + machineFormulaBound tm := by
  rw [stepBitCircuit_gateCount]
  have hsize := stepAtLabel_size tm width label
    (liftBit tm width (workingCapacity tm width)
      (width_le_workingCapacity tm width) bit)
  have hmachine := stmtBound_le_machineFormulaBound tm label
  omega

/-- Summing separately compiled output-bit circuits costs at most
linear in the public row width. This is a budget, rather than a yet
constructed shared multi-output transition circuit. -/
theorem sum_stepBitCircuit_gateCount_le
    (tm : Turing.FinTM2) (width : ℕ)
    (label : tm.Λ) :
    (@Finset.univ (BitIndex tm width)
      (bitIndexFintype tm width)).sum
        (fun bit => (stepBitCircuit tm width label bit).1) ≤
      (bitBase tm + width * bitPerCell tm) *
        (1 + machineFormulaBound tm) := by
  letI : Fintype (BitIndex tm width) :=
    bitIndexFintype tm width
  have hsum :
      (∑ bit : BitIndex tm width,
        (stepBitCircuit tm width label bit).1) ≤
        Fintype.card (BitIndex tm width) *
          (1 + machineFormulaBound tm) := by
    calc
      _ ≤ ∑ _bit : BitIndex tm width,
            (1 + machineFormulaBound tm) := by
          apply Finset.sum_le_sum
          intro bit _
          exact stepBitCircuit_gateCount_le tm width label bit
      _ = _ := by simp
  simpa [bitIndex_card] using hsum

end Undec.Core.Holant.Problem.TM2MachineStepSize
