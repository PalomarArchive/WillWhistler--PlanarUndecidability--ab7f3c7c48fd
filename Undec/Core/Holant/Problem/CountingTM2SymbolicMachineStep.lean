module

public import Undec.Core.Holant.Problem.CountingTM2SymbolicStatementCorrectness

/-!
# Symbolic execution of one fixed finite-machine instruction

For a public boundary row of width `W`, the physical interpreter uses
`W + machinePushBudget + 1` working cells. The machine-wide push budget
pays for transient pushes within a statement; the last cell makes the
symbolic top-slot read meaningful even when `W` is zero. The resulting
Boolean formulas use only the public width-`W` row bits.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.TM2SymbolicMachineStep

open scoped Classical
open Undec.Core.Holant.Problem.TM2FiniteAlphabet
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2StatementBuffer
open Undec.Core.Holant.Problem.TM2WorkingBufferInput
open Undec.Core.Holant.Problem.TM2SymbolicConfiguration
open Undec.Core.Holant.Problem.TM2SymbolicStatement

/-- The buffer includes the maximum number of pushes within one
statement, even if later instructions pop those symbols. -/
noncomputable def workingCapacity (tm : Turing.FinTM2)
    (width : ℕ) : ℕ :=
  width + machinePushBudget tm + 1

theorem width_le_workingCapacity (tm : Turing.FinTM2)
    (width : ℕ) :
    width ≤ workingCapacity tm width := by
  unfold workingCapacity
  omega

theorem workingCapacity_positive (tm : Turing.FinTM2)
    (width : ℕ) :
    0 < workingCapacity tm width := by
  unfold workingCapacity
  omega

/-- Every written symbol of this label belongs to the fixed finite
alphabet used by the public row code. -/
theorem label_written_reachable (tm : Turing.FinTM2)
    (label : tm.Λ) :
    stmtWrittenSymbols (tm.m label) ⊆
      machineReachableSymbols tm := by
  intro symbol hsymbol
  apply Set.mem_union_right
  exact Set.mem_iUnion.mpr ⟨label, hsymbol⟩

/-- A symbolic output row for the given machine label, represented as
Boolean formulas over the public input-row bits. -/
noncomputable def stepAtLabel (tm : Turing.FinTM2)
    (width : ℕ) (label : tm.Λ) :
    SymbolicCfg tm (workingCapacity tm width)
      (@Fintype.card (BitIndex tm width)
        (bitIndexFintype tm width)) :=
  simulate tm (workingCapacity tm width)
    (@Fintype.card (BitIndex tm width)
      (bitIndexFintype tm width))
    (workingCapacity_positive tm width)
    (tm.m label) (label_written_reachable tm label)
    (fromPublicRow tm width (workingCapacity tm width))

/-- Exact one-step semantics on every supported width-`W` physical
row. The existential carries the temporary buffer's support and width
proofs; no circuit-size or time claim is made here. -/
theorem stepAtLabel_realizes
    (tm : Turing.FinTM2) (width : ℕ) (label : tm.Λ)
    (cfg : BoundedCfg tm width) :
    ∃ result : BoundedCfg tm (workingCapacity tm width),
      result.val =
        @Turing.TM2.stepAux tm.K tm.Γ tm.Λ tm.σ
          tm.kDecidableEq (tm.m label) cfg.val.var cfg.val.stk ∧
      Realizes tm (workingCapacity tm width)
        (@Fintype.card (BitIndex tm width)
          (bitIndexFintype tm width))
        (stepAtLabel tm width label) result
        (bitVector tm width cfg) := by
  have hsafe :
      @SafeWithin tm.K tm.Λ tm.σ tm.Γ tm.kDecidableEq
        (tm.m label) cfg.val.var cfg.val.stk
        (workingCapacity tm width) := by
    apply safeWithin_of_pushBudget (tm.m label)
      cfg.val.var cfg.val.stk width
      (workingCapacity tm width) cfg.property.2
    have hbudget := stmtPushBudget_le_machine tm label
    unfold workingCapacity
    omega
  have hreal := fromPublicRow_realizes tm width
    (workingCapacity tm width)
    (width_le_workingCapacity tm width) cfg
  obtain ⟨result, hresult, hresultReal⟩ :=
    simulate_realizes tm (workingCapacity tm width)
      (@Fintype.card (BitIndex tm width)
        (bitIndexFintype tm width))
      (workingCapacity_positive tm width)
      (tm.m label) (label_written_reachable tm label)
      (fromPublicRow tm width (workingCapacity tm width))
      (widenCfg tm width (workingCapacity tm width)
        (width_le_workingCapacity tm width) cfg)
      (bitVector tm width cfg) hreal hsafe
  refine ⟨result, ?_, ?_⟩
  · simpa [widenCfg] using hresult
  · exact hresultReal

end Undec.Core.Holant.Problem.TM2SymbolicMachineStep
