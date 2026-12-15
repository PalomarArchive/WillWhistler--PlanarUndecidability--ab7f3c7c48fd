module

public import Undec.Core.Holant.Problem.CountingTM2PhysicalStackUpdate

/-!
# Temporary buffer for a complete TM2 statement

The tableau width bounds configurations at step boundaries. A Mathlib
TM2 `Stmt` may push and then pop before one step finishes, so its
intermediate stack can be wider than both boundary configurations.
`SafeWithin` records every visited intermediate stack and every push's
spare-cell condition. Initial width W plus the fixed statement push
budget suffices, including for branches and even-exponent machines.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.TM2StatementBuffer

open Undec.Core.Holant.Problem.TM2FiniteAlphabet

/-- Every intermediate storage in an executed statement fits within
`capacity`, and each executed push has a free cell beforehand. -/
def SafeWithin
    {K Λ σ : Type} {Γ : K → Type} [DecidableEq K]
    (stmt : Turing.TM2.Stmt Γ Λ σ)
    (state : σ) (storage : ∀ k, List (Γ k))
    (capacity : ℕ) : Prop :=
  (∀ k, (storage k).length ≤ capacity) ∧
    match stmt with
    | .push target write rest =>
        (storage target).length < capacity ∧
          SafeWithin rest state
            (Function.update storage target
              (write state :: storage target)) capacity
    | .peek target read rest =>
        SafeWithin rest
          (read state (storage target).head?) storage capacity
    | .pop target read rest =>
        SafeWithin rest
          (read state (storage target).head?)
          (Function.update storage target
            (storage target).tail) capacity
    | .load update rest =>
        SafeWithin rest (update state) storage capacity
    | .branch condition first second =>
        if condition state then
          SafeWithin first state storage capacity
        else SafeWithin second state storage capacity
    | .goto _ => True
    | .halt => True

/-- Every statement is safe in a buffer at least its initial width
plus its maximum number of pushes on an executed branch. -/
theorem safeWithin_of_pushBudget
    {K Λ σ : Type} {Γ : K → Type} [DecidableEq K]
    (stmt : Turing.TM2.Stmt Γ Λ σ)
    (state : σ) (storage : ∀ k, List (Γ k))
    (initialWidth capacity : ℕ)
    (hinitial : ∀ k, (storage k).length ≤ initialWidth)
    (hcapacity : initialWidth + stmtPushBudget stmt ≤ capacity) :
    SafeWithin stmt state storage capacity := by
  induction stmt generalizing state storage initialWidth capacity with
  | push target write rest ih =>
      have hcurrent : ∀ k, (storage k).length ≤ capacity := by
        intro k
        have := hinitial k
        dsimp [stmtPushBudget] at hcapacity
        omega
      change (∀ k, (storage k).length ≤ capacity) ∧
        (storage target).length < capacity ∧
        SafeWithin rest state
          (Function.update storage target
            (write state :: storage target)) capacity
      refine ⟨hcurrent, ?_, ?_⟩
      · have := hinitial target
        dsimp [stmtPushBudget] at hcapacity
        omega
      · apply ih state
          (Function.update storage target
            (write state :: storage target))
          (initialWidth + 1) capacity
        · intro k
          by_cases hk : k = target
          · subst k
            simpa using Nat.add_le_add_right
              (hinitial target) 1
          · simpa [hk] using
              (Nat.le_trans (hinitial k) (Nat.le_succ _))
        · dsimp [stmtPushBudget] at hcapacity
          omega
  | peek target read rest ih =>
      refine ⟨(fun k => (hinitial k).trans (by omega)), ?_⟩
      exact ih (read state (storage target).head?) storage
        initialWidth capacity hinitial hcapacity
  | pop target read rest ih =>
      refine ⟨(fun k => (hinitial k).trans (by omega)), ?_⟩
      apply ih (read state (storage target).head?)
        (Function.update storage target (storage target).tail)
        initialWidth capacity
      · intro k
        by_cases hk : k = target
        · subst k
          have htail : (storage target).tail.length ≤
              (storage target).length := by simp
          simpa using htail.trans (hinitial target)
        · simpa [hk] using hinitial k
      · exact hcapacity
  | load update rest ih =>
      refine ⟨(fun k => (hinitial k).trans (by omega)), ?_⟩
      exact ih (update state) storage initialWidth capacity
        hinitial hcapacity
  | branch condition first second ihFirst ihSecond =>
      refine ⟨(fun k => (hinitial k).trans (by omega)), ?_⟩
      by_cases hcondition : condition state = true
      · simp only [hcondition]
        apply ihFirst state storage initialWidth capacity hinitial
        dsimp [stmtPushBudget] at hcapacity
        omega
      · simp only [hcondition]
        apply ihSecond state storage initialWidth capacity hinitial
        dsimp [stmtPushBudget] at hcapacity
        omega
  | goto _ =>
      exact ⟨(fun k => (hinitial k).trans (by omega)), trivial⟩
  | halt =>
      exact ⟨(fun k => (hinitial k).trans (by omega)), trivial⟩

/-- For a fixed finite machine, the same machine-dependent temporary
buffer serves every statement label and every width-bounded input. -/
theorem machineStatement_safeWithin
    (tm : Turing.FinTM2)
    (width : ℕ)
    (cfg : Undec.Core.Holant.Problem.TM2FiniteBitCoding.BoundedCfg
      tm width)
    (label : tm.Λ) :
    SafeWithin (tm.m label) cfg.val.var cfg.val.stk
      (width + machinePushBudget tm) := by
  letI := tm.kDecidableEq
  apply safeWithin_of_pushBudget
    (tm.m label) cfg.val.var cfg.val.stk width
    (width + machinePushBudget tm) cfg.property.2
  have := stmtPushBudget_le_machine tm label
  omega

end Undec.Core.Holant.Problem.TM2StatementBuffer
