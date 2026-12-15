module

public import Undec.Core.Holant.Complexity.PolynomialBound
public import Undec.Core.Holant.Complexity.BitModel
public import Undec.Core.Holant.Complexity.TM2.Composition
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Tactic

/-!
# Polynomial output size from a finite TM2 time witness

One machine label executes a finite statement tree, so it can push only a
fixed number of stack symbols. A run bounded by a polynomial in its input
length therefore has polynomial output length. This supplies the size field
needed to package arbitrary machine-certified recovery functions as
structured programs.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2OutputSize

open Turing

/-- An upper bound on the number of pushes along any path through one TM2
statement tree. -/
def pushBudget {K Λ σ : Type*} {Γ : K → Type*} :
    Turing.TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ next => pushBudget next + 1
  | .peek _ _ next => pushBudget next
  | .pop _ _ next => pushBudget next
  | .load _ next => pushBudget next
  | .branch _ left right => max (pushBudget left) (pushBudget right)
  | .goto _ => 0
  | .halt => 0

/-- Executing a single statement can extend any one stack by no more than
the statement's push budget. -/
theorem stepAux_stack_length_le
    {K Λ σ : Type*} {Γ : K → Type*}
    [DecidableEq K]
    (statement : Turing.TM2.Stmt Γ Λ σ)
    (state : σ) (tapes : ∀ k, List (Γ k)) (k : K) :
    ((Turing.TM2.stepAux statement state tapes).stk k).length ≤
      (tapes k).length + pushBudget statement := by
  induction statement generalizing state tapes with
  | push target symbol next ih =>
      have h := ih state
        (Function.update tapes target
          (symbol state :: tapes target))
      have hstack :
          (Function.update tapes target
            (symbol state :: tapes target) k).length ≤
            (tapes k).length + 1 := by
        by_cases heq : k = target
        · subst k
          simp
        · simp [Function.update_of_ne heq]
      simp only [Turing.TM2.stepAux, pushBudget]
      omega
  | peek target transform next ih =>
      simpa only [Turing.TM2.stepAux, pushBudget] using
        ih (transform state (tapes target).head?) tapes
  | pop target transform next ih =>
      have h := ih (transform state (tapes target).head?)
        (Function.update tapes target (tapes target).tail)
      have hstack :
          (Function.update tapes target
            (tapes target).tail k).length ≤
            (tapes k).length := by
        by_cases heq : k = target
        · subst k
          simp
        · simp [Function.update_of_ne heq]
      simp only [Turing.TM2.stepAux, pushBudget]
      omega
  | load transform next ih =>
      simpa only [Turing.TM2.stepAux, pushBudget] using
        ih (transform state) tapes
  | branch test left right ihleft ihright =>
      simp only [Turing.TM2.stepAux, pushBudget]
      by_cases h : test state = true
      · simp only [h, Bool.cond_true]
        exact (ihleft state tapes).trans
          (Nat.add_le_add_left (Nat.le_max_left _ _) _)
      · simp only [h, Bool.cond_false]
        exact (ihright state tapes).trans
          (Nat.add_le_add_left (Nat.le_max_right _ _) _)
  | goto _ => simp [Turing.TM2.stepAux, pushBudget]
  | halt => simp [Turing.TM2.stepAux, pushBudget]

/-- A fixed finite program has one uniform push budget for all labels. -/
noncomputable def machinePushBudget (tm : Turing.FinTM2) : ℕ :=
  by
    letI := tm.ΛFin
    exact Finset.univ.sup (fun label : tm.Λ => pushBudget (tm.m label))

theorem label_pushBudget_le_machine (tm : Turing.FinTM2)
    (label : tm.Λ) :
    pushBudget (tm.m label) ≤ machinePushBudget tm := by
  letI := tm.ΛFin
  have h : pushBudget (tm.m label) ≤
      (Finset.univ : Finset tm.Λ).sup
        (fun l : tm.Λ => pushBudget (tm.m l)) :=
    Finset.le_sup
      (f := fun l : tm.Λ => pushBudget (tm.m l))
      (Finset.mem_univ label)
  simpa [machinePushBudget] using h

/-- Every machine step increases the length of any fixed stack by at most
the uniform label budget. -/
theorem machineStep_stack_length_le (tm : Turing.FinTM2)
    (config next : tm.Cfg) (k : tm.K)
    (hstep : tm.step config = some next) :
    (next.stk k).length ≤
      (config.stk k).length + machinePushBudget tm := by
  rcases config with ⟨label, state, tapes⟩
  cases label with
  | none => simp [Turing.FinTM2.step, Turing.TM2.step] at hstep
  | some label =>
      have hnext :
          next = Turing.TM2.stepAux (tm.m label) state tapes := by
        have hoption :
            some next =
              some (Turing.TM2.stepAux (tm.m label) state tapes) := by
          simpa [Turing.FinTM2.step, Turing.TM2.step]
            using hstep.symm
        exact Option.some.inj hoption
      subst next
      exact (stepAux_stack_length_le (tm.m label) state tapes k).trans
        (Nat.add_le_add_left
          (label_pushBudget_le_machine tm label) _)

/-- Length of one named stack in an optional configuration. -/
def stackLength (tm : Turing.FinTM2) (k : tm.K) :
    Option tm.Cfg → ℕ
  | none => 0
  | some config => (config.stk k).length

theorem bindStep_stackLength_le (tm : Turing.FinTM2)
    (k : tm.K) (config : Option tm.Cfg) :
    stackLength tm k (config.bind tm.step) ≤
      stackLength tm k config + machinePushBudget tm := by
  cases config with
  | none => simp [stackLength, Option.bind]
  | some config =>
      cases hstep : Turing.TM2.step tm.m config with
      | none => simp [stackLength, Option.bind, hstep]
      | some next =>
          simpa [stackLength, Option.bind, hstep] using
            machineStep_stack_length_le tm config next k hstep

/-- After `n` steps, any one stack has gained at most `n` times the
uniform statement budget. -/
theorem iterate_stackLength_le (tm : Turing.FinTM2)
    (k : tm.K) (n : ℕ) (initial : Option tm.Cfg) :
    stackLength tm k
        ((flip Option.bind tm.step)^[n] initial) ≤
      stackLength tm k initial + n * machinePushBudget tm := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hstep := bindStep_stackLength_le tm k
        ((flip Option.bind tm.step)^[n] initial)
      change stackLength tm k
          ((flip Option.bind tm.step) ((flip Option.bind tm.step)^[n] initial)) ≤
        stackLength tm k ((flip Option.bind tm.step)^[n] initial) +
          machinePushBudget tm at hstep
      nlinarith

private theorem initList_stackLength_le (tm : Turing.FinTM2)
    (input : List (tm.Γ tm.k₀)) (k : tm.K) :
    stackLength tm k (some (Turing.initList tm input)) ≤
      input.length := by
  by_cases h : k = tm.k₀
  · subst k
    simp [stackLength, Turing.initList]
  · simp [stackLength, Turing.initList, h]

private theorem haltList_output_stackLength (tm : Turing.FinTM2)
    (output : List (tm.Γ tm.k₁)) :
    stackLength tm tm.k₁ (some (Turing.haltList tm output)) =
      output.length := by
  simp [stackLength, Turing.haltList]

/-- A polynomial-time TM2 witness has an explicit polynomial bound on the
length of its output word. -/
theorem witness_output_length_le
    {Input Output InputSymbol OutputSymbol : Type}
    {inputEncode : Input → List InputSymbol}
    {outputEncode : Output → List OutputSymbol}
    {function : Input → Output}
    (witness : Turing.TM2ComputableInPolyTime
      inputEncode outputEncode function)
    (input : Input) :
    (outputEncode (function input)).length ≤
      (inputEncode input).length +
        witness.time.eval (inputEncode input).length *
          machinePushBudget witness.tm := by
  let run := witness.outputsFun input
  have hrun := run.evals_in_steps
  have hrun' :
      ((flip Option.bind witness.tm.step)^[run.steps]
        (some (Turing.initList witness.tm
          (witness.inputAlphabet.invFun <$> inputEncode input)))) =
        some (Turing.haltList witness.tm
          (witness.outputAlphabet.invFun <$>
            outputEncode (function input))) := by
    exact hrun
  have hlength := iterate_stackLength_le witness.tm witness.tm.k₁
    run.steps
    (some (Turing.initList witness.tm
      (witness.inputAlphabet.invFun <$> inputEncode input)))
  rw [hrun'] at hlength
  have hsteps : run.steps ≤
      witness.time.eval (inputEncode input).length :=
    run.steps_le_m
  have hinit := initList_stackLength_le witness.tm
    (witness.inputAlphabet.invFun <$> inputEncode input)
    witness.tm.k₁
  have hinit' :
      stackLength witness.tm witness.tm.k₁
        (some (Turing.initList witness.tm
          (witness.inputAlphabet.invFun <$> inputEncode input))) ≤
        (inputEncode input).length := by
    simpa using hinit
  have hfinal :
      (outputEncode (function input)).length =
        stackLength witness.tm witness.tm.k₁
          (some (Turing.haltList witness.tm
            (witness.outputAlphabet.invFun <$>
              outputEncode (function input)))) := by
    simpa using (haltList_output_stackLength witness.tm
      (witness.outputAlphabet.invFun <$>
        outputEncode (function input))).symm
  rw [hfinal]
  nlinarith [Nat.mul_le_mul_right
    (machinePushBudget witness.tm) hsteps]

/-- Every standard polynomial-time TM2 function has polynomial output size
under the same two encodings. -/
theorem polytime_output_size
    {Input Output : Type}
    {inputEncoding : BitEncoding Input}
    {outputEncoding : BitEncoding Output}
    {function : Input → Output}
    (hpolytime : Complexity.PolytimeComputable
      inputEncoding outputEncoding function) :
    Complexity.PolynomialOutputSize
      inputEncoding outputEncoding function := by
  obtain ⟨witness⟩ := hpolytime
  apply Complexity.PolynomialOutputSize.of_polynomial_bound
    (Polynomial.X + witness.time *
      Polynomial.C (machinePushBudget witness.tm))
  intro input
  simpa [BitEncoding.size] using
    witness_output_length_le witness input

/-- Standard polynomial-time witnesses compose with no separately supplied
output-size premise: that bound is already forced by the first machine. -/
theorem comp_polytime_witnesses
    {Input Middle Output InputSymbol MiddleSymbol OutputSymbol : Type}
    {inputEncode : Input → List InputSymbol}
    {middleEncode : Middle → List MiddleSymbol}
    {outputEncode : Output → List OutputSymbol}
    {firstFunction : Input → Middle}
    {secondFunction : Middle → Output}
    (first : Nonempty
      (Turing.TM2ComputableInPolyTime
        inputEncode middleEncode firstFunction))
    (second : Nonempty
      (Turing.TM2ComputableInPolyTime
        middleEncode outputEncode secondFunction)) :
    Nonempty
      (Turing.TM2ComputableInPolyTime
        inputEncode outputEncode
        (secondFunction ∘ firstFunction)) := by
  obtain ⟨first⟩ := first
  exact Complexity.tm2Polytime_comp_of_output_length
    ⟨first⟩ second
    (Polynomial.X + first.time *
      Polynomial.C (machinePushBudget first.tm))
    (fun input => by
      simpa using witness_output_length_le first input)

/-- Polynomial-time computability is closed under function composition
without an extra output-size field in the statement. -/
theorem comp_polytime
    {Input Middle Output : Type}
    {inputEncoding : BitEncoding Input}
    {middleEncoding : BitEncoding Middle}
    {outputEncoding : BitEncoding Output}
    {firstFunction : Input → Middle}
    {secondFunction : Middle → Output}
    (first : Complexity.PolytimeComputable
      inputEncoding middleEncoding firstFunction)
    (second : Complexity.PolytimeComputable
      middleEncoding outputEncoding secondFunction) :
    Complexity.PolytimeComputable
      inputEncoding outputEncoding
      (secondFunction ∘ firstFunction) := by
  exact comp_polytime_witnesses first second

end Undec.Core.Holant.Complexity.TM2OutputSize
