module

public import Undec.Core.Holant.Problem.CountingBooleanExpressionRawRows

/-!
# Postfix stream for a Boolean expression's gate rows

The verifier formula is a tree, while the physical gate printer can
process a framed stream. Every expression constructor contributes one
numeric token in postorder. A total stack fold records the next gate
index, earlier subexpression outputs, and emitted numeric rows.

The theorem here is semantic. A standard-TM2 implementation of the
fold is the next physical obligation.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.BooleanExpression

open scoped Classical

/-- Postfix instruction tokens: tags 0/1 are constants, tag 2 carries
an external input wire, and tags 3/4 apply negation/conjunction to
outputs on the stack. -/
def postfixTokens {inputs : ℕ} :
    BooleanExpression inputs → List (ℕ × ℕ)
  | .falseExpr => [(0, 0)]
  | .trueExpr => [(1, 0)]
  | .input wire => [(2, wire.val)]
  | .neg child => postfixTokens child ++ [(3, 0)]
  | .conj first second =>
      postfixTokens first ++ postfixTokens second ++ [(4, 0)]

@[simp] theorem postfix_length
    {inputs : ℕ} (expr : BooleanExpression inputs) :
    (postfixTokens expr).length = expr.size := by
  induction expr with
  | falseExpr | trueExpr | input _ => rfl
  | neg child ih => simp [postfixTokens, size, ih]
  | conj first second ihFirst ihSecond =>
      simp [postfixTokens, size, ihFirst, ihSecond]
      omega

private theorem size_pos {inputs : ℕ}
    (expr : BooleanExpression inputs) :
    0 < expr.size := by
  induction expr with
  | falseExpr | trueExpr | input _ => simp [size]
  | neg child ih => simp [size]
  | conj first second ihFirst ihSecond => simp [size]

/-- State of the total postfix gate-row interpreter. Its `stack`
contains earlier gate numbers, top first. -/
structure PostfixState where
  next : ℕ
  stack : List ℕ
  rows : List (List ℕ)
  deriving DecidableEq

/-- One total numeric postfix transition. Malformed underflow tokens
leave the state unchanged, but typed expression streams never underflow. -/
def postfixStep (state : PostfixState)
    (token : ℕ × ℕ) : PostfixState :=
  match token with
  | (0, _) =>
      ⟨state.next + 1, state.next :: state.stack,
        state.rows ++ [[0, 0, 0]]⟩
  | (1, _) =>
      ⟨state.next + 1, state.next :: state.stack,
        state.rows ++ [[1, 0, 0]]⟩
  | (2, wire) =>
      ⟨state.next + 1, state.next :: state.stack,
        state.rows ++ [[2, wire, 0]]⟩
  | (3, _) =>
      match state.stack with
      | wire :: rest =>
          ⟨state.next + 1, state.next :: rest,
            state.rows ++ [[3, wire, 0]]⟩
      | [] => state
  | (4, _) =>
      match state.stack with
      | right :: left :: rest =>
          ⟨state.next + 1, state.next :: rest,
            state.rows ++ [[4, left, right]]⟩
      | _ => state
  | _ => state

/-- Interpret a physical-order numeric token list. -/
def runPostfix (state : PostfixState)
    (tokens : List (ℕ × ℕ)) : PostfixState :=
  tokens.foldl postfixStep state

@[simp] theorem runPostfix_append
    (state : PostfixState)
    (first second : List (ℕ × ℕ)) :
    runPostfix state (first ++ second) =
      runPostfix (runPostfix state first) second := by
  simp [runPostfix, List.foldl_append]

/-- Any well-typed expression stream pushes exactly its final gate
number and appends exactly the compiler's postfix rows. -/
theorem runPostfix_expr
    {inputs : ℕ} (expr : BooleanExpression inputs)
    (state : PostfixState) :
    runPostfix state (postfixTokens expr) =
      ⟨state.next + expr.size,
        (state.next + expr.size - 1) :: state.stack,
        state.rows ++ rawRowsFrom state.next expr⟩ := by
  induction expr generalizing state with
  | falseExpr =>
      simp [runPostfix, postfixTokens, postfixStep,
        size, rawRowsFrom]
  | trueExpr =>
      simp [runPostfix, postfixTokens, postfixStep,
        size, rawRowsFrom]
  | input wire =>
      simp [runPostfix, postfixTokens, postfixStep,
        size, rawRowsFrom]
  | neg child ih =>
      rw [postfixTokens, runPostfix_append, ih]
      simp [runPostfix, postfixStep, rawRowsFrom,
        size, List.append_assoc]
      have hpos := size_pos child
      omega
  | conj first second ihFirst ihSecond =>
      rw [postfixTokens, runPostfix_append,
        runPostfix_append, ihFirst, ihSecond]
      simp [runPostfix, postfixStep, rawRowsFrom,
        size, List.append_assoc]
      have hfirst := size_pos first
      have hsecond := size_pos second
      omega

end Undec.Core.Holant.Problem.BooleanExpression
