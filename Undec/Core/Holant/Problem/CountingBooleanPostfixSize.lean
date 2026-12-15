module

public import Undec.Core.Holant.Problem.CountingBooleanPostfixStepProgram
public import Undec.Core.Holant.Complexity.Structured.ThreadedListFold
public import Mathlib.Tactic

/-!
# Physical size of postfix gate-row states

The potential gives stack entries twice their ordinary framed-list
cost. When a unary or binary gate consumes stack entries, that credit
pays for their second framing in the emitted row table. The only new
unbounded payloads are the next gate index and an external-input wire
named in an input token.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.BooleanExpression.PostfixStepProgram

open Undec.Core.Holant.Complexity.TM2ThreadedListFold
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "L" => listBitEncoding N
local notation "R" => listBitEncoding L
local notation "T" => prodBitEncoding N N
local notation "S" => prodBitEncoding (prodBitEncoding N L) R

/-- Credit two stack frames for each live wire, plus actual row-table bits. -/
def potential (state : FlatState) : ℕ :=
  2 * (L).size state.1.2 + (R).size state.2

private theorem tokenCount_append_singleton
    {α : Type} (encoding : BitEncoding α)
    (values : List α) (last : α) :
    listEncodingTokenCount encoding (values ++ [last]) =
      listEncodingTokenCount encoding values +
        encoding.size last + 1 := by
  induction values with
  | nil => simp [listEncodingTokenCount]; omega
  | cons value values ih =>
      simp [listEncodingTokenCount, ih]
      omega

/-- One total postfix transition increases the weighted physical
potential by at most the size of the next index, the token's operand,
and a fixed framing allowance. -/
theorem potential_step_le
    (state : FlatState) (token : ℕ × ℕ) :
    potential (flatStep state token) ≤
      potential state +
        4 * (N).size state.1.1 +
          4 * (N).size token.2 + 64 := by
  rcases state with ⟨⟨next, stack⟩, rows⟩
  rcases token with ⟨tag, operand⟩
  have hzero : (N).size 0 = 0 := by
    rw [natBitEncoding_size_eq_natSize]
    decide
  have hone : (N).size 1 = 1 := by
    rw [natBitEncoding_size_eq_natSize]
    decide
  have htwo : (N).size 2 = 2 := by
    rw [natBitEncoding_size_eq_natSize]
    decide
  have hthree : (N).size 3 = 2 := by
    rw [natBitEncoding_size_eq_natSize]
    decide
  have hfour : (N).size 4 = 3 := by
    rw [natBitEncoding_size_eq_natSize]
    decide
  by_cases h0 : tag = 0
  · subst tag
    simp [potential, flatStep,
      BooleanExpression.postfixStep,
      listBitEncoding_size, listEncodingTokenCount,
      tokenCount_append_singleton, hzero]
    omega
  by_cases h1 : tag = 1
  · subst tag
    simp [potential, flatStep,
      BooleanExpression.postfixStep,
      listBitEncoding_size, listEncodingTokenCount,
      tokenCount_append_singleton, hzero, hone]
    omega
  by_cases h2 : tag = 2
  · subst tag
    simp [potential, flatStep,
      BooleanExpression.postfixStep,
      listBitEncoding_size, listEncodingTokenCount,
      tokenCount_append_singleton, hzero, htwo]
    omega
  by_cases h3 : tag = 3
  · subst tag
    rcases stack with _ | ⟨first, rest⟩
    · simp [potential, flatStep,
        BooleanExpression.postfixStep]
      omega
    · simp [potential, flatStep,
        BooleanExpression.postfixStep,
        listBitEncoding_size, listEncodingTokenCount,
        tokenCount_append_singleton, hzero, hthree]
      omega
  by_cases h4 : tag = 4
  · subst tag
    rcases stack with _ | ⟨first, rest⟩
    · simp [potential, flatStep,
        BooleanExpression.postfixStep]
      omega
    rcases rest with _ | ⟨second, tail⟩
    · simp [potential, flatStep,
        BooleanExpression.postfixStep]
      omega
    · simp [potential, flatStep,
        BooleanExpression.postfixStep,
        listBitEncoding_size, listEncodingTokenCount,
        tokenCount_append_singleton, hfour]
      omega
  rcases stack with _ | ⟨first, rest⟩
  · simp [potential, flatStep,
      BooleanExpression.postfixStep,
      h0, h1, h2, h3, h4]
    omega
  rcases rest with _ | ⟨second, tail⟩ <;>
    simp [potential, flatStep,
      BooleanExpression.postfixStep,
      h0, h1, h2, h3, h4] <;> omega

/-- Even malformed tokens cannot advance the next gate index by more
than one. -/
theorem next_step_le
    (state : FlatState) (token : ℕ × ℕ) :
    (step.run (state, token)).1.1 ≤ state.1.1 + 1 := by
  rw [step_run]
  rcases state with ⟨⟨next, stack⟩, rows⟩
  rcases token with ⟨tag, operand⟩
  by_cases h0 : tag = 0
  · subst tag
    simp [flatStep, BooleanExpression.postfixStep]
  by_cases h1 : tag = 1
  · subst tag
    simp [flatStep, BooleanExpression.postfixStep]
  by_cases h2 : tag = 2
  · subst tag
    simp [flatStep, BooleanExpression.postfixStep]
  by_cases h3 : tag = 3
  · subst tag
    rcases stack with _ | ⟨first, rest⟩ <;>
      simp [flatStep, BooleanExpression.postfixStep]
  by_cases h4 : tag = 4
  · subst tag
    rcases stack with _ | ⟨first, rest⟩
    · simp [flatStep, BooleanExpression.postfixStep]
    rcases rest with _ | ⟨second, tail⟩ <;>
      simp [flatStep, BooleanExpression.postfixStep]
  rcases stack with _ | ⟨first, rest⟩
  · simp [flatStep, BooleanExpression.postfixStep,
      h0, h1, h2, h3, h4]
  rcases rest with _ | ⟨second, tail⟩ <;>
    simp [flatStep, BooleanExpression.postfixStep,
      h0, h1, h2, h3, h4]

theorem next_step_size_le
    (state : FlatState) (token : ℕ × ℕ) :
    (N).size (step.run (state, token)).1.1 ≤
      (N).size state.1.1 + 1 := by
  have hnext := next_step_le state token
  have hmono := natBitEncoding_size_mono hnext
  have hsucc := natBitEncoding_size_succ_le state.1.1
  omega

theorem potential_step_run_le
    (state : FlatState) (token : ℕ × ℕ) :
    potential (step.run (state, token)) ≤
      potential state +
        4 * (N).size state.1.1 +
          4 * (N).size token.2 + 64 := by
  rw [step_run]
  exact potential_step_le state token

/-- The combined potential and gate-index length after any number of
physical postfix transitions. The bound includes every input operand
exactly once. -/
theorem fold_bounds
    (initial : FlatState) (tokens : List (ℕ × ℕ)) :
    (N).size (stateAfter step.run initial tokens).1.1 ≤
        (N).size initial.1.1 + tokens.length ∧
      potential (stateAfter step.run initial tokens) ≤
        potential initial +
          tokens.length *
            (4 * (N).size initial.1.1 +
              4 * tokens.length + 64) +
          4 * (tokens.map (fun token => (N).size token.2)).sum := by
  induction tokens generalizing initial with
  | nil =>
      simp
  | cons token tokens ih =>
      let next := step.run (initial, token)
      have hstepNext := next_step_size_le initial token
      have hstepPotential := potential_step_run_le initial token
      have htail := ih next
      change (N).size next.1.1 ≤
        (N).size initial.1.1 + 1 at hstepNext
      change potential next ≤
        potential initial +
          4 * (N).size initial.1.1 +
          4 * (N).size token.2 + 64 at hstepPotential
      simp only [stateAfter, List.foldl_cons,
        List.length_cons, List.map_cons, List.sum_cons]
      change (N).size (stateAfter step.run next tokens).1.1 ≤
          (N).size initial.1.1 + (tokens.length + 1) ∧
        potential (stateAfter step.run next tokens) ≤
          potential initial +
            (tokens.length + 1) *
              (4 * (N).size initial.1.1 +
                4 * (tokens.length + 1) + 64) +
            4 * ((N).size token.2 +
              (tokens.map (fun token => (N).size token.2)).sum)
      constructor
      · omega
      · nlinarith

private theorem operandCost_le_encoded
    (tokens : List (ℕ × ℕ)) :
    (tokens.map (fun token => (N).size token.2)).sum ≤
      (listBitEncoding T).size tokens := by
  induction tokens with
  | nil =>
      simp [listBitEncoding_size, listEncodingTokenCount]
  | cons token tokens ih =>
      rcases token with ⟨tag, operand⟩
      simp only [List.map_cons, List.sum_cons,
        listBitEncoding_size, listEncodingTokenCount,
        prodBitEncoding_size] at ih ⊢
      omega

private theorem state_size_eq (state : FlatState) :
    (S).size state =
      4 * (N).size state.1.1 + potential state + 3 := by
  rcases state with ⟨⟨next, stack⟩, rows⟩
  simp [potential, prodBitEncoding_size]
  omega

/-- Every prefix state of the total postfix interpreter has a
quadratic physical-size envelope in the complete supplied initial
state and token stream. This holds even for malformed streams. -/
theorem step_prefixBound :
    IntermediateStateSizeBound S T step.run
      (Undec.Core.Holant.Complexity.monomialMajorant 128 2) := by
  intro initial entries consumed remaining hprefix
  let publicBits := (inputEncoding S T).size (initial, entries)
  have hconsumed : consumed.length ≤ publicBits := by
    have hlen : consumed.length ≤ entries.length := by
      rw [hprefix]
      simp
    have henc := length_le_listBitEncodingSize T entries
    change entries.length ≤ (listBitEncoding T).size entries at henc
    have hpart : (listBitEncoding T).size entries ≤ publicBits := by
      simp [publicBits, prodBitEncoding_size]
    omega
  have hinitialIndex : (N).size initial.1.1 ≤ publicBits := by
    simp [publicBits, prodBitEncoding_size]
    omega
  have hinitialPotential : potential initial ≤ publicBits := by
    have hsize := state_size_eq initial
    have hpart : (S).size initial ≤ publicBits := by
      simp [publicBits, prodBitEncoding_size]
      omega
    omega
  have hoperand :
      (consumed.map (fun token => (N).size token.2)).sum ≤
        publicBits := by
    have hcost := operandCost_le_encoded consumed
    have hsum :
        (consumed.map (fun token => (N).size token.2)).sum ≤
        (entries.map (fun token => (N).size token.2)).sum := by
      rw [hprefix]
      simp only [List.map_append, List.sum_append]
      omega
    have hfull := operandCost_le_encoded entries
    have hpart : (listBitEncoding T).size entries ≤ publicBits := by
      simp [publicBits, prodBitEncoding_size]
    omega
  obtain ⟨hnext, hpotential⟩ := fold_bounds initial consumed
  let result := stateAfter step.run initial consumed
  have hfactor :
      4 * (N).size initial.1.1 +
        4 * consumed.length + 64 ≤
          8 * publicBits + 64 := by omega
  have hproduct :
      consumed.length *
        (4 * (N).size initial.1.1 +
          4 * consumed.length + 64) ≤
            publicBits * (8 * publicBits + 64) :=
    Nat.mul_le_mul hconsumed hfactor
  have hsize := state_size_eq result
  simp only [Undec.Core.Holant.Complexity.monomialMajorant_eval]
  change (S).size result ≤
    128 * (publicBits + 1) ^ 2
  nlinarith

/-- Physical standard-TM2 fold over any framed numeric postfix stream.
The preceding quadratic prefix bound supplies its runtime certificate. -/
noncomputable def run :
    Program (FlatState × List (ℕ × ℕ)) FlatState
      (inputEncoding S T) S :=
  threadedListFold S T step 128 2 step_prefixBound

@[simp] theorem run_eq_fold
    (initial : FlatState) (tokens : List (ℕ × ℕ)) :
    run.run (initial, tokens) =
      stateAfter step.run initial tokens := by
  simp [run, threadedListFold_run, foldWords_eq_stateAfter]

/-- Conversion to the semantic stack interpreter's state. -/
def asPostfixState (state : FlatState) :
    BooleanExpression.PostfixState :=
  ⟨state.1.1, state.1.2, state.2⟩

/-- Conversion back to the state represented by physical frames. -/
def ofPostfixState
    (state : BooleanExpression.PostfixState) : FlatState :=
  ((state.next, state.stack), state.rows)

@[simp] theorem of_as_state (state : FlatState) :
    ofPostfixState (asPostfixState state) = state := by
  rcases state with ⟨⟨next, stack⟩, rows⟩
  rfl

theorem run_semantic
    (initial : FlatState) (tokens : List (ℕ × ℕ)) :
    run.run (initial, tokens) =
      ofPostfixState
        (BooleanExpression.runPostfix
          (asPostfixState initial) tokens) := by
  rw [run_eq_fold]
  induction tokens generalizing initial with
  | nil =>
      simp [stateAfter, BooleanExpression.runPostfix]
  | cons token tokens ih =>
      rw [show stateAfter step.run initial
            (token :: tokens) =
          stateAfter step.run
            (step.run (initial, token)) tokens by rfl]
      rw [ih]
      simp only [BooleanExpression.runPostfix,
        List.foldl_cons]
      change ofPostfixState
          (BooleanExpression.runPostfix
            (asPostfixState (step.run (initial, token)))
              tokens) =
        ofPostfixState
          (BooleanExpression.runPostfix
            (BooleanExpression.postfixStep
              (asPostfixState initial) token) tokens)
      congr 1
      rw [step_run]
      rcases initial with ⟨⟨next, stack⟩, rows⟩
      rfl

/-- On tokens from an actual Boolean expression, the physical TM2
fold emits exactly the gate rows of the recursive circuit compiler. -/
theorem run_expression
    {inputs : ℕ} (expr : BooleanExpression inputs)
    (next : ℕ) (stack : List ℕ)
    (rows : List (List ℕ)) :
    run.run (((next, stack), rows),
      BooleanExpression.postfixTokens expr) =
        ((next + expr.size,
          (next + expr.size - 1) :: stack),
          rows ++ BooleanExpression.rawRowsFrom next expr) := by
  rw [run_semantic, BooleanExpression.runPostfix_expr]
  rfl

end Undec.Core.Holant.Problem.BooleanExpression.PostfixStepProgram
