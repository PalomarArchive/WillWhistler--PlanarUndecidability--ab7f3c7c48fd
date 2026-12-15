module

public import Undec.Core.Holant.Problem.CountingBooleanExpressionPostfix
public import Undec.Core.Holant.Complexity.Structured.FixedProgramList
public import Undec.Core.Holant.Complexity.Structured.FramedListDropPrefix
public import Undec.Core.Holant.Complexity.Structured.FramedListLength
public import Undec.Core.Holant.Complexity.Structured.FramedListSelect
public import Undec.Core.Holant.Complexity.Structured.Natural
public import Undec.Core.Holant.Complexity.Structured.Conditional

/-!
# One physical postfix gate-row transition

The state and token are finite nested products and framed numeric lists.
This module assembles one total transition from standard-TM2 primitives.
It does not infer polynomial time for an unbounded number of iterations;
that needs an intermediate-state size bound for the threaded fold.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.BooleanExpression.PostfixStepProgram

open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "L" => listBitEncoding N
local notation "R" => listBitEncoding L
local notation "T" => prodBitEncoding N N
local notation "S" => prodBitEncoding (prodBitEncoding N L) R
local notation "I" => prodBitEncoding S T

/-- Flattened physical state: next gate, wire stack, emitted rows. -/
abbrev FlatState := (ℕ × List ℕ) × List (List ℕ)

/-- Exact total transition on the physically represented state. -/
def flatStep (state : FlatState) (token : ℕ × ℕ) : FlatState :=
  let result :=
    BooleanExpression.postfixStep
      ⟨state.1.1, state.1.2, state.2⟩ token
  ((result.next, result.stack), result.rows)

private noncomputable def emit
    (tag left right : Program (FlatState × (ℕ × ℕ)) ℕ I N)
    (tail : Program (FlatState × (ℕ × ℕ)) (List ℕ) I L) :
    Program (FlatState × (ℕ × ℕ)) FlatState I S := by
  let old := projectFirst S T
  let header := (projectFirst (prodBitEncoding N L) R).comp old
  let next := (projectFirst N L).comp header
  let rows := (projectSecond (prodBitEncoding N L) R).comp old
  let next' := successor.comp next
  let pushed := (appendFramedList N).comp
    (((singletonFramedList N).comp next).fanout tail)
  let row := listFixedPrograms I N [tag, left, right]
  let newRows := (appendFramedList L).comp
    (rows.fanout ((singletonFramedList L).comp row))
  exact (next'.fanout pushed).fanout newRows

@[simp] private theorem emit_run
    (tag left right : Program (FlatState × (ℕ × ℕ)) ℕ I N)
    (tail : Program (FlatState × (ℕ × ℕ)) (List ℕ) I L)
    (state : FlatState) (token : ℕ × ℕ) :
    (emit tag left right tail).run (state, token) =
      ((state.1.1 + 1,
        state.1.1 :: tail.run (state, token)),
        state.2 ++ [[tag.run (state, token),
          left.run (state, token), right.run (state, token)]]) := by
  simp [emit]

/-- A standard-TM2 program for exactly one postfix token. It is total
on malformed tags and stack underflow, agreeing with `flatStep`. -/
@[no_expose]
noncomputable def step :
    Program (FlatState × (ℕ × ℕ)) FlatState I S := by
  let old : Program _ _ I S := projectFirst S T
  let token : Program _ _ I T := projectSecond S T
  let tag : Program _ _ I N :=
    (projectFirst N N).comp token
  let operand : Program _ _ I N :=
    (projectSecond N N).comp token
  let header : Program _ _ I (prodBitEncoding N L) :=
    (projectFirst (prodBitEncoding N L) R).comp old
  let stack : Program _ _ I L :=
    (projectSecond N L).comp header
  let zero : Program _ _ I N := constant I N 0
  let one : Program _ _ I N := constant I N 1
  let three : Program _ _ I N := constant I N 3
  let four : Program _ _ I N := constant I N 4
  let top : Program _ _ I N :=
    (selectFramedListGetD N 0).comp (zero.fanout stack)
  let second : Program _ _ I N :=
    (selectFramedListGetD N 0).comp (one.fanout stack)
  let dropOne : Program _ _ I L :=
    (dropPrefixFramedList N 1).comp stack
  let dropTwo : Program _ _ I L :=
    (dropPrefixFramedList N 2).comp stack
  let leaf0 := emit zero zero zero stack
  let leaf1 := emit one zero zero stack
  let leaf2 := emit (constant I N 2) operand zero stack
  let unary := emit three top zero dropOne
  let binary := emit four second top dropTwo
  let length : Program _ _ I N :=
    (lengthFramedList N).comp stack
  let hasOne : Program _ _ I boolBitEncoding :=
    lessThan.comp (zero.fanout length)
  let hasTwo : Program _ _ I boolBitEncoding :=
    lessThan.comp (one.fanout length)
  let unarySafe := (selectByBool S).comp
    (hasOne.fanout (unary.fanout old))
  let binarySafe := (selectByBool S).comp
    (hasTwo.fanout (binary.fanout old))
  let equals (value : ℕ) : Program _ _ I boolBitEncoding :=
    equal.comp (tag.fanout (constant I N value))
  let branch (value : ℕ) (yes no : Program _ _ I S) :
      Program _ _ I S :=
    (selectByBool S).comp ((equals value).fanout (yes.fanout no))
  exact branch 0 leaf0
    (branch 1 leaf1
      (branch 2 leaf2
        (branch 3 unarySafe
          (branch 4 binarySafe old))))

@[simp] theorem step_run
    (state : FlatState) (token : ℕ × ℕ) :
    step.run (state, token) = flatStep state token := by
  rcases token with ⟨tag, operand⟩
  rcases state with ⟨⟨next, stack⟩, rows⟩
  by_cases h0 : tag = 0
  · subst tag
    simp [step, flatStep, BooleanExpression.postfixStep, emit]
  by_cases h1 : tag = 1
  · subst tag
    simp [step, flatStep, BooleanExpression.postfixStep, emit]
  by_cases h2 : tag = 2
  · subst tag
    simp [step, flatStep, BooleanExpression.postfixStep, emit]
  by_cases h3 : tag = 3
  · subst tag
    rcases stack with _ | ⟨first, rest⟩ <;>
      simp [step, flatStep, BooleanExpression.postfixStep, emit]
  by_cases h4 : tag = 4
  · subst tag
    rcases stack with _ | ⟨first, rest⟩
    · simp [step, flatStep, BooleanExpression.postfixStep, emit]
    rcases rest with _ | ⟨second, tail⟩ <;>
      simp [step, flatStep, BooleanExpression.postfixStep, emit]
  rcases stack with _ | ⟨first, rest⟩
  · simp [step, flatStep, BooleanExpression.postfixStep, emit,
      h0, h1, h2, h3, h4]
  rcases rest with _ | ⟨second, tail⟩
  · simp [step, flatStep, BooleanExpression.postfixStep, emit,
      h0, h1, h2, h3, h4]
  · simp [step, flatStep, BooleanExpression.postfixStep, emit,
      h0, h1, h2, h3, h4]

end Undec.Core.Holant.Problem.BooleanExpression.PostfixStepProgram
