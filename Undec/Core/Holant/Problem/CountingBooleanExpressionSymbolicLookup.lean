module

public import Undec.Core.Holant.Problem.CountingBooleanExpressionFiniteLookup

/-!
# Finite lookup on symbolic one-hot expressions

The earlier finite-table compiler reads one-hot public input wires.
For a sequence of TM2 instructions, later state and stack values are
themselves Boolean expressions. This module proves lookup semantics
when each one-hot bit is an expression, and bounds the resulting size
by a fixed multiple of the largest incoming expression.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.BooleanExpression

variable {inputs : ℕ}
open scoped Classical

def symbolicLookupTerm
    {A B : Type*} [DecidableEq B]
    (function : A → B) (target : B)
    (signal : A → BooleanExpression inputs)
    (value : A) : BooleanExpression inputs :=
  if function value = target then signal value else .falseExpr

/-- A finite truth table applied to already-computed one-hot
expressions. -/
noncomputable def symbolicLookup
    {A B : Type*} [Fintype A] [DecidableEq B]
    (function : A → B) (target : B)
    (signal : A → BooleanExpression inputs) :
    BooleanExpression inputs :=
  bigOr ((Finset.univ : Finset A).toList.map
    (symbolicLookupTerm function target signal))

theorem symbolicLookup_eval
    {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]
    (function : A → B) (target : B)
    (signal : A → BooleanExpression inputs)
    (actual : A) (input : Fin inputs → Bool)
    (honeHot : ∀ value : A,
      (signal value).eval input = decide (actual = value)) :
    (symbolicLookup function target signal).eval input =
      decide (function actual = target) := by
  classical
  let terms := (Finset.univ : Finset A).toList.map
    (symbolicLookupTerm function target signal)
  by_cases htarget : function actual = target
  · have hmem : signal actual ∈ terms := by
      apply List.mem_map.mpr
      exact ⟨actual, by simp,
        by simp [symbolicLookupTerm, htarget]⟩
    have hany : terms.any (fun term => term.eval input) = true := by
      exact List.any_eq_true.mpr ⟨signal actual, hmem,
        by simpa using honeHot actual⟩
    simpa [symbolicLookup, terms, eval_bigOr, htarget] using hany
  · have hany : terms.any (fun term => term.eval input) = false := by
      apply Bool.eq_false_iff.mpr
      intro htrue
      obtain ⟨term, hmem, heval⟩ := List.any_eq_true.mp htrue
      obtain ⟨value, _, hterm⟩ := List.mem_map.mp hmem
      by_cases hvalue : function value = target
      · simp [symbolicLookupTerm, hvalue] at hterm
        subst term
        have hsignal := honeHot value
        rw [hsignal] at heval
        have hEq : actual = value := by simpa using heval
        exact htarget (hEq ▸ hvalue)
      · simp [symbolicLookupTerm, hvalue] at hterm
        subst term
        simp [BooleanExpression.eval] at heval
    simpa [symbolicLookup, terms, eval_bigOr, htarget] using hany

/-- The formula size grows by at most the fixed table size times the
largest incoming one-hot expression size. -/
theorem symbolicLookup_size_le
    {A B : Type*} [Fintype A] [DecidableEq B]
    (function : A → B) (target : B)
    (signal : A → BooleanExpression inputs)
    (limit : ℕ)
    (hsize : ∀ value : A, (signal value).size ≤ limit) :
    (symbolicLookup function target signal).size ≤
      1 + (max 1 limit + 4) * Fintype.card A := by
  classical
  let terms := (Finset.univ : Finset A).toList.map
    (symbolicLookupTerm function target signal)
  have hsum : (terms.map BooleanExpression.size).sum ≤
      terms.length * max 1 limit := by
    have hraw := List.sum_le_length_nsmul
      (terms.map BooleanExpression.size) (max 1 limit) (by
        intro value hvalue
        obtain ⟨term, hterm, rfl⟩ := List.mem_map.mp hvalue
        obtain ⟨argument, _, rfl⟩ := List.mem_map.mp hterm
        by_cases h : function argument = target
        · simpa [symbolicLookupTerm, h] using
            (le_trans (hsize argument) (le_max_right 1 limit))
        · simp [symbolicLookupTerm, h,
            BooleanExpression.size])
    simpa [nsmul_eq_mul] using hraw
  have hlength : terms.length = Fintype.card A := by
    simp [terms]
  rw [symbolicLookup, size_bigOr]
  change 1 + (terms.map BooleanExpression.size).sum +
      4 * terms.length ≤
        1 + (max 1 limit + 4) * Fintype.card A
  rw [hlength]
  rw [hlength, Nat.mul_comm] at hsum
  rw [Nat.add_mul]
  omega

/-- One truth-table row for a function of two symbolic one-hot fields. -/
def symbolicLookupPairTerm
    {A B C : Type*} [DecidableEq C]
    (function : A × B → C) (target : C)
    (firstSignal : A → BooleanExpression inputs)
    (secondSignal : B → BooleanExpression inputs)
    (pair : A × B) : BooleanExpression inputs :=
  if function pair = target then
    .conj (firstSignal pair.1) (secondSignal pair.2)
  else .falseExpr

noncomputable def symbolicLookupPair
    {A B C : Type*} [Fintype A] [Fintype B] [DecidableEq C]
    (function : A × B → C) (target : C)
    (firstSignal : A → BooleanExpression inputs)
    (secondSignal : B → BooleanExpression inputs) :
    BooleanExpression inputs :=
  bigOr ((Finset.univ : Finset (A × B)).toList.map
    (symbolicLookupPairTerm function target
      firstSignal secondSignal))

theorem symbolicLookupPair_eval
    {A B C : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (function : A × B → C) (target : C)
    (firstSignal : A → BooleanExpression inputs)
    (secondSignal : B → BooleanExpression inputs)
    (actualFirst : A) (actualSecond : B)
    (input : Fin inputs → Bool)
    (hfirst : ∀ value : A,
      (firstSignal value).eval input =
        decide (actualFirst = value))
    (hsecond : ∀ value : B,
      (secondSignal value).eval input =
        decide (actualSecond = value)) :
    (symbolicLookupPair function target
      firstSignal secondSignal).eval input =
      decide (function (actualFirst, actualSecond) = target) := by
  classical
  let terms := (Finset.univ : Finset (A × B)).toList.map
    (symbolicLookupPairTerm function target
      firstSignal secondSignal)
  by_cases htarget : function (actualFirst, actualSecond) = target
  · have hmem :
        (.conj (firstSignal actualFirst)
          (secondSignal actualSecond) :
          BooleanExpression inputs) ∈ terms := by
      apply List.mem_map.mpr
      exact ⟨(actualFirst, actualSecond), by simp,
        by simp [symbolicLookupPairTerm, htarget]⟩
    have hany : terms.any (fun term => term.eval input) = true := by
      apply List.any_eq_true.mpr
      refine ⟨.conj (firstSignal actualFirst)
        (secondSignal actualSecond), hmem, ?_⟩
      simp [BooleanExpression.eval,
        hfirst actualFirst, hsecond actualSecond]
    simpa [symbolicLookupPair, terms, eval_bigOr,
      htarget] using hany
  · have hany : terms.any (fun term => term.eval input) = false := by
      apply Bool.eq_false_iff.mpr
      intro htrue
      obtain ⟨term, hmem, heval⟩ := List.any_eq_true.mp htrue
      obtain ⟨pair, _, hterm⟩ := List.mem_map.mp hmem
      by_cases hpair : function pair = target
      · simp [symbolicLookupPairTerm, hpair] at hterm
        subst term
        have hbool :
            ((firstSignal pair.1).eval input &&
              (secondSignal pair.2).eval input) = true := by
          simpa [BooleanExpression.eval] using heval
        have hboth := Bool.and_eq_true_iff.mp hbool
        have ha : actualFirst = pair.1 := by
          have h := hboth.1
          rw [hfirst pair.1] at h
          simpa using h
        have hb : actualSecond = pair.2 := by
          have h := hboth.2
          rw [hsecond pair.2] at h
          simpa using h
        have hp : (actualFirst, actualSecond) = pair :=
          Prod.ext ha hb
        exact htarget (hp ▸ hpair)
      · simp [symbolicLookupPairTerm, hpair] at hterm
        subst term
        simp [BooleanExpression.eval] at heval
    simpa [symbolicLookupPair, terms, eval_bigOr,
      htarget] using hany

theorem symbolicLookupPair_size_le
    {A B C : Type*} [Fintype A] [Fintype B]
    [DecidableEq C]
    (function : A × B → C) (target : C)
    (firstSignal : A → BooleanExpression inputs)
    (secondSignal : B → BooleanExpression inputs)
    (firstLimit secondLimit : ℕ)
    (hfirst : ∀ value : A,
      (firstSignal value).size ≤ firstLimit)
    (hsecond : ∀ value : B,
      (secondSignal value).size ≤ secondLimit) :
    (symbolicLookupPair function target
      firstSignal secondSignal).size ≤
      1 + (max 1 (firstLimit + secondLimit + 1) + 4) *
        (Fintype.card A * Fintype.card B) := by
  classical
  let terms := (Finset.univ : Finset (A × B)).toList.map
    (symbolicLookupPairTerm function target
      firstSignal secondSignal)
  let limit := max 1 (firstLimit + secondLimit + 1)
  have hsum : (terms.map BooleanExpression.size).sum ≤
      terms.length * limit := by
    have hraw := List.sum_le_length_nsmul
      (terms.map BooleanExpression.size) limit (by
        intro value hvalue
        obtain ⟨term, hterm, rfl⟩ := List.mem_map.mp hvalue
        obtain ⟨pair, _, rfl⟩ := List.mem_map.mp hterm
        by_cases h : function pair = target
        · have hleft := hfirst pair.1
          have hright := hsecond pair.2
          simp only [symbolicLookupPairTerm, h,
            ↓reduceIte, BooleanExpression.size]
          dsimp [limit]
          omega
        · simp [symbolicLookupPairTerm, h,
            BooleanExpression.size, limit])
    simpa [nsmul_eq_mul] using hraw
  have hlength : terms.length =
      Fintype.card A * Fintype.card B := by
    simp [terms, Fintype.card_prod]
  rw [symbolicLookupPair, size_bigOr]
  change 1 + (terms.map BooleanExpression.size).sum +
      4 * terms.length ≤
        1 + (limit + 4) *
          (Fintype.card A * Fintype.card B)
  rw [hlength]
  rw [hlength, Nat.mul_comm] at hsum
  rw [Nat.add_mul]
  omega

end Undec.Core.Holant.Problem.BooleanExpression
