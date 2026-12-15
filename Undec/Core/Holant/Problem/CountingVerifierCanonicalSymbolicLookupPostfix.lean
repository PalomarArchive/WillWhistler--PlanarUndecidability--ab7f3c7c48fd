module

public import Undec.Core.Holant.Problem.CountingVerifierCanonicalWorkingCellPostfix
public import Undec.Core.Holant.Problem.CountingBooleanExpressionSymbolicLookup

/-!
# Physical finite lookup on symbolic one-hot streams

After a fixed TM2 instruction updates the state, its one-hot signals
are formulas rather than direct input wires. This construction expands
a fixed finite truth table over supplied physical signal-stream
programs. It is the stream operation used by symbolic push, load,
peek, and pop.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.VerifierCanonicalSymbolicLookupPostfix

open scoped Classical
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Problem.BooleanExpression

local notation "N" => natBitEncoding
local notation "T" => prodBitEncoding N N
local notation "L" => listBitEncoding T

/-- A fixed truth-table row either copies the supplied one-hot signal
stream or emits false. -/
noncomputable def termProgram
    {Context : Type} {A B : Type*} [DecidableEq B]
    (contextEncoding : BitEncoding Context)
    (function : A → B) (target : B) (value : A)
    (signal : A → Program Context (List (ℕ × ℕ))
      contextEncoding L) :
    Program Context (List (ℕ × ℕ)) contextEncoding L :=
  if function value = target then signal value
  else constant contextEncoding L [(0, 0)]

theorem termProgram_run
    {Context : Type} {A B : Type*} [DecidableEq B]
    (contextEncoding : BitEncoding Context)
    (function : A → B) (target : B) (value : A)
    (signal : A → Program Context (List (ℕ × ℕ))
      contextEncoding L) (context : Context) :
    (termProgram contextEncoding function target value signal).run
        context =
      if function value = target then (signal value).run context
      else [(0, 0)] := by
  by_cases h : function value = target <;>
    simp [termProgram, h]

/-- Physical fixed-table expansion over symbolic input streams. -/
noncomputable def program
    {Context : Type} {A B : Type*} [Fintype A] [DecidableEq B]
    (contextEncoding : BitEncoding Context)
    (function : A → B) (target : B)
    (signal : A → Program Context (List (ℕ × ℕ))
      contextEncoding L) :
    Program Context (List (ℕ × ℕ)) contextEncoding L :=
  PostfixDisjunction.program.comp
    (listFixedPrograms contextEncoding L
      ((Finset.univ : Finset A).toList.map
        (fun value => termProgram contextEncoding
          function target value signal)))

/-- The physical lookup reproduces the exact syntax of symbolic
finite lookup, once each incoming signal stream is exact. -/
theorem program_symbolicLookup
    {Context : Type} {A B : Type*} [Fintype A] [DecidableEq B]
    (contextEncoding : BitEncoding Context)
    (function : A → B) (target : B)
    (signal : A → Program Context (List (ℕ × ℕ))
      contextEncoding L)
    (inputs : Context → ℕ)
    (signalFormula : ∀ context, A →
      BooleanExpression (inputs context))
    (hsignal : ∀ value context,
      (signal value).run context =
        (signalFormula context value).postfixTokens)
    (context : Context) :
    (program contextEncoding function target signal).run context =
      (symbolicLookup function target
        (signalFormula context)).postfixTokens := by
  simp only [program, Program.comp_run,
    listFixedPrograms_run, List.map_map,
    PostfixDisjunction.program_run,
    symbolicLookup, PostfixDisjunction.postfixTokens_bigOr]
  congr 1
  apply List.map_congr_left
  intro value _
  simp only [Function.comp_apply]
  rw [termProgram_run]
  by_cases h : function value = target <;>
    simp [symbolicLookupTerm, h,
      BooleanExpression.postfixTokens,
      hsignal value context]

/-- One selected row of a two-field symbolic lookup concatenates
the two incoming one-hot streams and a conjunction marker. -/
noncomputable def pairTermProgram
    {Context : Type} {A B C : Type*} [DecidableEq C]
    (contextEncoding : BitEncoding Context)
    (function : A × B → C) (target : C) (pair : A × B)
    (first : A → Program Context (List (ℕ × ℕ))
      contextEncoding L)
    (second : B → Program Context (List (ℕ × ℕ))
      contextEncoding L) :
    Program Context (List (ℕ × ℕ)) contextEncoding L :=
  if function pair = target then
    PostfixConditionalEquality.concatenate contextEncoding
      [first pair.1, second pair.2,
        constant contextEncoding L [(4, 0)]]
  else constant contextEncoding L [(0, 0)]

theorem pairTermProgram_run
    {Context : Type} {A B C : Type*} [DecidableEq C]
    (contextEncoding : BitEncoding Context)
    (function : A × B → C) (target : C) (pair : A × B)
    (first : A → Program Context (List (ℕ × ℕ))
      contextEncoding L)
    (second : B → Program Context (List (ℕ × ℕ))
      contextEncoding L) (context : Context) :
    (pairTermProgram contextEncoding function target pair
      first second).run context =
      if function pair = target then
        (first pair.1).run context ++
          (second pair.2).run context ++ [(4, 0)]
      else [(0, 0)] := by
  by_cases h : function pair = target <;>
    simp [pairTermProgram, h,
      PostfixConditionalEquality.concatenate_run]

/-- Physical finite pair lookup on two symbolic one-hot stream
families. -/
noncomputable def pairProgram
    {Context : Type} {A B C : Type*}
    [Fintype A] [Fintype B] [DecidableEq C]
    (contextEncoding : BitEncoding Context)
    (function : A × B → C) (target : C)
    (first : A → Program Context (List (ℕ × ℕ))
      contextEncoding L)
    (second : B → Program Context (List (ℕ × ℕ))
      contextEncoding L) :
    Program Context (List (ℕ × ℕ)) contextEncoding L :=
  PostfixDisjunction.program.comp
    (listFixedPrograms contextEncoding L
      ((Finset.univ : Finset (A × B)).toList.map
        (fun pair => pairTermProgram contextEncoding
          function target pair first second)))

/-- Exact printed syntax of symbolic two-field finite lookup. -/
theorem pairProgram_symbolicLookupPair
    {Context : Type} {A B C : Type*}
    [Fintype A] [Fintype B] [DecidableEq C]
    (contextEncoding : BitEncoding Context)
    (function : A × B → C) (target : C)
    (first : A → Program Context (List (ℕ × ℕ))
      contextEncoding L)
    (second : B → Program Context (List (ℕ × ℕ))
      contextEncoding L)
    (inputs : Context → ℕ)
    (firstFormula : ∀ context, A →
      BooleanExpression (inputs context))
    (secondFormula : ∀ context, B →
      BooleanExpression (inputs context))
    (hfirst : ∀ value context,
      (first value).run context =
        (firstFormula context value).postfixTokens)
    (hsecond : ∀ value context,
      (second value).run context =
        (secondFormula context value).postfixTokens)
    (context : Context) :
    (pairProgram contextEncoding function target
      first second).run context =
      (symbolicLookupPair function target
        (firstFormula context)
        (secondFormula context)).postfixTokens := by
  simp only [pairProgram, Program.comp_run,
    listFixedPrograms_run, List.map_map,
    PostfixDisjunction.program_run,
    symbolicLookupPair, PostfixDisjunction.postfixTokens_bigOr]
  congr 1
  apply List.map_congr_left
  intro pair _
  simp only [Function.comp_apply]
  rw [pairTermProgram_run]
  by_cases h : function pair = target <;>
    simp [symbolicLookupPairTerm, h,
      BooleanExpression.postfixTokens,
      hfirst pair.1 context,
      hsecond pair.2 context,
      List.append_assoc]

end Undec.Core.Holant.Problem.VerifierCanonicalSymbolicLookupPostfix
