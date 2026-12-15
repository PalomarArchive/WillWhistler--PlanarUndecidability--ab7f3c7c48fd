module

public import Undec.Core.Holant.Problem.CountingVerifierTableauParsimony

/-!
# Finite alphabet and polynomial width of every verifier tableau row

The deterministic tableau uses a totalized transition to pad a halted
run. The already proved one-step support and growth bounds extend to
this totalized transition, including its stationary halt case. Every
row therefore has a fixed finite alphabet and a source-paid polynomial
stack-width bound.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.TM2DeterministicTableau

open Undec.Core.Holant.Problem.TM2FiniteAlphabet

theorem totalStep_preserves_support
    (tm : Turing.FinTM2) (cfg : tm.Cfg)
    (hcfg : CfgSupported tm
      (machineReachableSymbols tm) cfg) :
    CfgSupported tm (machineReachableSymbols tm)
      (totalStep tm.step cfg) := by
  cases hstep : tm.step cfg with
  | none =>
      have htotal : totalStep tm.step cfg = cfg := by
        change (tm.step cfg).getD cfg = cfg
        rw [hstep]
        rfl
      rw [htotal]
      exact hcfg
  | some next =>
      have htotal : totalStep tm.step cfg = next := by
        change (tm.step cfg).getD cfg = next
        rw [hstep]
        rfl
      rw [htotal]
      exact step_preserves_support tm cfg next hstep hcfg

theorem iterate_totalStep_supported
    (tm : Turing.FinTM2) (cfg : tm.Cfg)
    (hcfg : CfgSupported tm
      (machineReachableSymbols tm) cfg)
    (steps : ℕ) :
    CfgSupported tm (machineReachableSymbols tm)
      ((totalStep tm.step)^[steps] cfg) := by
  induction steps with
  | zero => exact hcfg
  | succ steps ih =>
      rw [Function.iterate_succ_apply']
      exact totalStep_preserves_support tm _ ih

theorem rows_supported
    (tm : Turing.FinTM2)
    (input : List (tm.Γ tm.k₀))
    (time : ℕ) (index : Fin (time + 1)) :
    CfgSupported tm (machineReachableSymbols tm)
      (rows tm.step (Turing.initList tm input) time index) := by
  exact iterate_totalStep_supported tm (Turing.initList tm input)
    (initList_supported tm input) index.val

theorem totalStep_stack_length_le
    (tm : Turing.FinTM2) (cfg : tm.Cfg) (k : tm.K) :
    ((totalStep tm.step cfg).stk k).length ≤
      (cfg.stk k).length + machinePushBudget tm := by
  cases hstep : tm.step cfg with
  | none =>
      have htotal : totalStep tm.step cfg = cfg := by
        change (tm.step cfg).getD cfg = cfg
        rw [hstep]
        rfl
      rw [htotal]
      omega
  | some next =>
      have htotal : totalStep tm.step cfg = next := by
        change (tm.step cfg).getD cfg = next
        rw [hstep]
        rfl
      rw [htotal]
      exact step_stack_length_le tm cfg next hstep k

theorem iterate_totalStep_stack_length_le
    (tm : Turing.FinTM2) (cfg : tm.Cfg)
    (steps : ℕ) (k : tm.K) :
    (((totalStep tm.step)^[steps] cfg).stk k).length ≤
      (cfg.stk k).length + steps * machinePushBudget tm := by
  induction steps with
  | zero => simp
  | succ steps ih =>
      rw [Function.iterate_succ_apply']
      have hlast := totalStep_stack_length_le tm
        ((totalStep tm.step)^[steps] cfg) k
      rw [Nat.succ_mul]
      omega

/-- Every canonical tableau row has stack width controlled by the
physical input length and the full time budget. -/
theorem rows_stack_length_le
    (tm : Turing.FinTM2)
    (input : List (tm.Γ tm.k₀))
    (time : ℕ) (index : Fin (time + 1)) (k : tm.K) :
    ((rows tm.step (Turing.initList tm input) time index).stk k).length ≤
      input.length + time * machinePushBudget tm := by
  have hstep := iterate_totalStep_stack_length_le
    tm (Turing.initList tm input) index.val k
  have hstart := initList_stack_length_le tm input k
  have hindex : index.val ≤ time := by omega
  have hmult := Nat.mul_le_mul_right
    (machinePushBudget tm) hindex
  change
    (((totalStep tm.step)^[index.val]
      (Turing.initList tm input)).stk k).length ≤
      input.length + time * machinePushBudget tm
  omega

end Undec.Core.Holant.Problem.TM2DeterministicTableau

namespace Undec.Core.Holant.Statement

open Undec.Core.Holant.Problem.TM2DeterministicTableau
open Undec.Core.Holant.Problem.TM2FiniteAlphabet

/-- Every row of the actual public verifier tableau uses only the
fixed machine-dependent finite alphabet, including after halting. -/
theorem CountingProblem.verifierRows_supported
    (problem : CountingProblem) (input : List Bool)
    (witness : Fin (problem.witnessLength.eval input.length) → Bool)
    (index : Fin (problem.verifierTimePolynomial.eval input.length + 1)) :
    CfgSupported problem.verifierMachine.tm
      (machineReachableSymbols problem.verifierMachine.tm)
      (problem.verifierRows input witness index) := by
  simpa [CountingProblem.verifierRows,
    CountingProblem.verifierInitialConfiguration] using
    rows_supported problem.verifierMachine.tm
      ((encodeBitPair (input, List.ofFn witness)).map
        problem.verifierMachine.inputAlphabet.invFun)
      (problem.verifierTimePolynomial.eval input.length) index

/-- Each physical stack in every actual verifier tableau row has a
polynomial width bound in the original public input length. -/
theorem CountingProblem.verifierRows_stack_length_le
    (problem : CountingProblem) (input : List Bool)
    (witness : Fin (problem.witnessLength.eval input.length) → Bool)
    (index : Fin (problem.verifierTimePolynomial.eval input.length + 1))
    (k : problem.verifierMachine.tm.K) :
    ((problem.verifierRows input witness index).stk k).length ≤
      problem.verifierStackPolynomial.eval input.length := by
  have hbound := rows_stack_length_le
    problem.verifierMachine.tm
    ((encodeBitPair (input, List.ofFn witness)).map
      problem.verifierMachine.inputAlphabet.invFun)
    (problem.verifierTimePolynomial.eval input.length) index k
  have hlength : (List.ofFn witness).length =
      problem.witnessLength.eval input.length := by simp
  rw [List.length_map,
    problem.verifierInput_length input (List.ofFn witness) hlength] at hbound
  simpa [CountingProblem.verifierRows,
    CountingProblem.verifierInitialConfiguration,
    CountingProblem.verifierStackPolynomial_eval] using hbound

end Undec.Core.Holant.Statement
