module

public import Undec.Core.Holant.Problem.CountingBooleanExpressionCompiler

/-!
# Finite lookup tables as Boolean expressions

The control state and each reachable stack alphabet of a fixed TM2 are
finite. A one-hot input code permits any fixed finite function to be
expressed as a disjunction over its truth table. The expression has a
size bound proportional to that finite domain, independent of the
public input length or tableau width.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.BooleanExpression

variable {inputs : ℕ}

/-- Derived Boolean disjunction. -/
def disj (first second : BooleanExpression inputs) :
    BooleanExpression inputs :=
  .neg (.conj (.neg first) (.neg second))

theorem eval_disj (first second : BooleanExpression inputs)
    (input : Fin inputs → Bool) :
    (disj first second).eval input =
      (first.eval input || second.eval input) := by
  cases hfirst : first.eval input <;>
    cases hsecond : second.eval input <;>
      simp [disj, BooleanExpression.eval, hfirst, hsecond]

theorem size_disj (first second : BooleanExpression inputs) :
    (disj first second).size = first.size + second.size + 4 := by
  simp [disj, BooleanExpression.size]
  omega

/-- Derived Boolean conditional. -/
def cond (test thenBranch elseBranch : BooleanExpression inputs) :
    BooleanExpression inputs :=
  disj (.conj test thenBranch)
    (.conj (.neg test) elseBranch)

theorem eval_cond (test thenBranch elseBranch : BooleanExpression inputs)
    (input : Fin inputs → Bool) :
    (cond test thenBranch elseBranch).eval input =
      (if test.eval input then thenBranch.eval input
        else elseBranch.eval input) := by
  cases htest : test.eval input <;>
    cases hthen : thenBranch.eval input <;>
      cases helse : elseBranch.eval input <;>
        simp [cond, eval_disj, BooleanExpression.eval,
          htest, hthen, helse]

/-- Disjunction of a finite ordered list of expressions. -/
def bigOr : List (BooleanExpression inputs) →
    BooleanExpression inputs
  | [] => .falseExpr
  | first :: rest => disj first (bigOr rest)

theorem eval_bigOr (terms : List (BooleanExpression inputs))
    (input : Fin inputs → Bool) :
    (bigOr terms).eval input =
      terms.any (fun term => term.eval input) := by
  induction terms with
  | nil => rfl
  | cons first rest ih =>
      simp [bigOr, eval_disj, ih]

theorem size_bigOr (terms : List (BooleanExpression inputs)) :
    (bigOr terms).size =
      1 + (terms.map BooleanExpression.size).sum +
        4 * terms.length := by
  induction terms with
  | nil => simp [bigOr, BooleanExpression.size]
  | cons first rest ih =>
      simp only [bigOr, size_disj, List.map_cons,
        List.sum_cons, List.length_cons, ih]
      omega

/-- One row of a finite one-hot lookup table. -/
def finiteLookupTerm
    {A B : Type*} [DecidableEq B]
    (function : A → B) (target : B)
    (wire : A → Fin inputs) (value : A) :
    BooleanExpression inputs :=
  if function value = target then .input (wire value)
  else .falseExpr

theorem finiteLookupTerm_size
    {A B : Type*} [DecidableEq B]
    (function : A → B) (target : B)
    (wire : A → Fin inputs) (value : A) :
    (finiteLookupTerm function target wire value).size = 1 := by
  by_cases h : function value = target <;>
    simp [finiteLookupTerm, h, BooleanExpression.size]

/-- Output bit for one value of a fixed finite function, assuming its
argument is supplied in one-hot input wires. -/
noncomputable def finiteLookup
    {A B : Type*} [Fintype A] [DecidableEq B]
    (function : A → B) (target : B)
    (wire : A → Fin inputs) : BooleanExpression inputs :=
  bigOr ((Finset.univ : Finset A).toList.map
    (finiteLookupTerm function target wire))

/-- A finite lookup reads the exact output value on every legal
one-hot encoding of its input. -/
theorem finiteLookup_eval
    {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]
    (function : A → B) (target : B)
    (wire : A → Fin inputs)
    (actual : A) (input : Fin inputs → Bool)
    (honeHot : ∀ value : A,
      input (wire value) = decide (actual = value)) :
    (finiteLookup function target wire).eval input =
      decide (function actual = target) := by
  classical
  by_cases htarget : function actual = target
  · have hmem :
        (.input (wire actual) : BooleanExpression inputs) ∈
          (Finset.univ : Finset A).toList.map
            (finiteLookupTerm function target wire) := by
        apply List.mem_map.mpr
        exact ⟨actual, by simp,
          by simp [finiteLookupTerm, htarget]⟩
    have hany :
        ((Finset.univ : Finset A).toList.map
          (finiteLookupTerm function target wire)).any
          (fun term => term.eval input) = true := by
      exact List.any_eq_true.mpr ⟨.input (wire actual), hmem,
        by simpa [BooleanExpression.eval] using honeHot actual⟩
    simp [finiteLookup, eval_bigOr, htarget, hany]
  · have hany :
        ((Finset.univ : Finset A).toList.map
          (finiteLookupTerm function target wire)).any
          (fun term => term.eval input) = false := by
      apply Bool.eq_false_iff.mpr
      intro htrue
      obtain ⟨term, hmem, heval⟩ := List.any_eq_true.mp htrue
      obtain ⟨value, _, hterm⟩ := List.mem_map.mp hmem
      by_cases hvalue : function value = target
      · simp [finiteLookupTerm, hvalue] at hterm
        subst term
        have hactual := honeHot value
        simp [BooleanExpression.eval, hactual] at heval
        have hEq : actual = value := by simpa using heval
        exact htarget (hEq ▸ hvalue)
      · simp [finiteLookupTerm, hvalue] at hterm
        subst term
        simp [BooleanExpression.eval] at heval
    simp [finiteLookup, eval_bigOr, htarget, hany]

/-- A fixed table entry contributes five expression nodes: one
one-hot input or false constant and four nodes for disjunction. -/
theorem finiteLookup_size
    {A B : Type*} [Fintype A] [DecidableEq B]
    (function : A → B) (target : B)
    (wire : A → Fin inputs) :
    (finiteLookup function target wire).size =
      1 + 5 * Fintype.card A := by
  classical
  rw [finiteLookup, size_bigOr]
  simp only [List.length_map, Finset.length_toList]
  have hmap :
      (((Finset.univ : Finset A).toList.map
        (finiteLookupTerm function target wire)).map
          BooleanExpression.size).sum =
        Fintype.card A := by
    simp [List.map_map, finiteLookupTerm_size]
  rw [hmap]
  simp
  omega

/-- One truth-table row for a function of two separately one-hot
encoded finite arguments. -/
def finiteLookupPairTerm
    {A B C : Type*} [DecidableEq C]
    (function : A × B → C) (target : C)
    (firstWire : A → Fin inputs)
    (secondWire : B → Fin inputs)
    (pair : A × B) : BooleanExpression inputs :=
  if function pair = target then
    .conj (.input (firstWire pair.1))
      (.input (secondWire pair.2))
  else .falseExpr

theorem finiteLookupPairTerm_size_le
    {A B C : Type*} [DecidableEq C]
    (function : A × B → C) (target : C)
    (firstWire : A → Fin inputs)
    (secondWire : B → Fin inputs)
    (pair : A × B) :
    (finiteLookupPairTerm function target
      firstWire secondWire pair).size ≤ 3 := by
  by_cases h : function pair = target <;>
    simp [finiteLookupPairTerm, h, BooleanExpression.size]

/-- Lookup over a pair of independently one-hot encoded finite values. -/
noncomputable def finiteLookupPair
    {A B C : Type*} [Fintype A] [Fintype B] [DecidableEq C]
    (function : A × B → C) (target : C)
    (firstWire : A → Fin inputs)
    (secondWire : B → Fin inputs) :
    BooleanExpression inputs :=
  bigOr ((Finset.univ : Finset (A × B)).toList.map
    (finiteLookupPairTerm function target firstWire secondWire))

theorem finiteLookupPair_eval
    {A B C : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (function : A × B → C) (target : C)
    (firstWire : A → Fin inputs)
    (secondWire : B → Fin inputs)
    (actualFirst : A) (actualSecond : B)
    (input : Fin inputs → Bool)
    (hfirst : ∀ value : A,
      input (firstWire value) = decide (actualFirst = value))
    (hsecond : ∀ value : B,
      input (secondWire value) = decide (actualSecond = value)) :
    (finiteLookupPair function target firstWire secondWire).eval
        input =
      decide (function (actualFirst, actualSecond) = target) := by
  classical
  let terms := (Finset.univ : Finset (A × B)).toList.map
    (finiteLookupPairTerm function target firstWire secondWire)
  by_cases htarget : function (actualFirst, actualSecond) = target
  · have hmem :
        (.conj (.input (firstWire actualFirst))
          (.input (secondWire actualSecond)) :
          BooleanExpression inputs) ∈ terms := by
      apply List.mem_map.mpr
      exact ⟨(actualFirst, actualSecond), by simp,
        by simp [finiteLookupPairTerm, htarget]⟩
    have hany : terms.any (fun term => term.eval input) = true := by
      apply List.any_eq_true.mpr
      refine ⟨.conj (.input (firstWire actualFirst))
        (.input (secondWire actualSecond)), hmem, ?_⟩
      simp [BooleanExpression.eval,
        hfirst actualFirst, hsecond actualSecond]
    simpa [finiteLookupPair, terms, eval_bigOr, htarget] using hany
  · have hany : terms.any (fun term => term.eval input) = false := by
      apply Bool.eq_false_iff.mpr
      intro htrue
      obtain ⟨term, hmem, heval⟩ := List.any_eq_true.mp htrue
      obtain ⟨pair, _, hterm⟩ := List.mem_map.mp hmem
      by_cases hpair : function pair = target
      · simp [finiteLookupPairTerm, hpair] at hterm
        subst term
        have hboth :
            input (firstWire pair.1) = true ∧
              input (secondWire pair.2) = true := by
          have hbool :
              (input (firstWire pair.1) &&
                input (secondWire pair.2)) = true := by
            simpa [BooleanExpression.eval] using heval
          exact Bool.and_eq_true_iff.mp hbool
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
      · simp [finiteLookupPairTerm, hpair] at hterm
        subst term
        simp [BooleanExpression.eval] at heval
    simpa [finiteLookupPair, terms, eval_bigOr, htarget] using hany

/-- A two-input finite lookup still has constant size for the fixed
machine, independent of the tableau width. -/
theorem finiteLookupPair_size_le
    {A B C : Type*} [Fintype A] [Fintype B]
    [DecidableEq C]
    (function : A × B → C) (target : C)
    (firstWire : A → Fin inputs)
    (secondWire : B → Fin inputs) :
    (finiteLookupPair function target firstWire secondWire).size ≤
      1 + 7 * (Fintype.card A * Fintype.card B) := by
  classical
  let terms := (Finset.univ : Finset (A × B)).toList.map
    (finiteLookupPairTerm function target firstWire secondWire)
  have hsum : (terms.map BooleanExpression.size).sum ≤
      terms.length * 3 := by
    have hraw := List.sum_le_length_nsmul
      (terms.map BooleanExpression.size) 3 (by
        intro value hvalue
        obtain ⟨term, hterm, rfl⟩ := List.mem_map.mp hvalue
        obtain ⟨pair, _, rfl⟩ := List.mem_map.mp hterm
        exact finiteLookupPairTerm_size_le function target
          firstWire secondWire pair)
    simpa [nsmul_eq_mul] using hraw
  have hlength : terms.length =
      Fintype.card A * Fintype.card B := by
    simp [terms, Fintype.card_prod]
  rw [finiteLookupPair, size_bigOr]
  change 1 + (terms.map BooleanExpression.size).sum +
      4 * terms.length ≤
        1 + 7 * (Fintype.card A * Fintype.card B)
  omega

end Undec.Core.Holant.Problem.BooleanExpression
