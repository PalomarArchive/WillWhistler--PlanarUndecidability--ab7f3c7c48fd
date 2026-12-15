module

public import Mathlib.Computability.Partrec

/-!
# Proof-level total algorithms

`TotalAlgorithm` separates a mathematical function from evidence that it is
computable in the standard partial-recursive sense. The function is total by
its Lean type; the `Computable` field prevents classical choice from serving
as the unrecorded implementation of a claimed algorithm.

Bit cost is deliberately absent here. Polynomial-time claims live in
`Undec.Core.Holant.Complexity` and require an explicit encoded machine witness.
-/

@[expose] public section

namespace Undec.Core.Holant.Algorithm

universe u v w

/-- Natural exponentiation is primitive recursive in its base and
exponent. -/
theorem primrec₂_natPow :
    Primrec₂ fun base exponent : ℕ => base ^ exponent :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

/-- A total mathematical function with a proof of effective
computability. -/
structure TotalAlgorithm (Input : Type u) (Output : Type v)
    [Primcodable Input] [Primcodable Output] where
  /-- Function computed by the algorithm. -/
  run : Input → Output
  /-- Standard computability witness for `run`. -/
  computable : Computable run

namespace TotalAlgorithm

variable {Input : Type u} {Middle : Type v} {Output : Type w}
variable [Primcodable Input] [Primcodable Middle] [Primcodable Output]

/-- Effective constant algorithm. -/
def const (output : Output) : TotalAlgorithm Input Output where
  run := fun _ => output
  computable := Computable.const output

/-- The effective identity algorithm. -/
def identity : TotalAlgorithm Input Input where
  run := id
  computable := Computable.id

/-- Effective first projection. -/
def first : TotalAlgorithm (Input × Middle) Input where
  run := Prod.fst
  computable := Computable.fst

/-- Effective second projection. -/
def second : TotalAlgorithm (Input × Middle) Middle where
  run := Prod.snd
  computable := Computable.snd

/-- Pair the outputs of two effective algorithms on a common input. -/
def pair (first : TotalAlgorithm Input Middle)
    (second : TotalAlgorithm Input Output) :
    TotalAlgorithm Input (Middle × Output) where
  run input := (first.run input, second.run input)
  computable := first.computable.pair second.computable

/-- Compose two proof-level total algorithms. -/
def comp (second : TotalAlgorithm Middle Output)
    (first : TotalAlgorithm Input Middle) :
    TotalAlgorithm Input Output where
  run := second.run ∘ first.run
  computable := second.computable.comp first.computable

/-- Every function on a finite primcodable input type has an effective
finite-table implementation.  This is useful for deliberately finite toy
classifiers; it carries no efficiency claim. -/
def ofFinite [Finite Input] (function : Input → Output) :
    TotalAlgorithm Input Output where
  run := function
  computable := (Primrec.dom_finite function).to_comp

@[simp]
theorem const_run (output : Output) (input : Input) :
    (const output : TotalAlgorithm Input Output).run input = output :=
  rfl

@[simp]
theorem identity_run (input : Input) :
    (identity : TotalAlgorithm Input Input).run input = input :=
  rfl

@[simp]
theorem comp_run (second : TotalAlgorithm Middle Output)
    (first : TotalAlgorithm Input Middle) (input : Input) :
    (second.comp first).run input = second.run (first.run input) :=
  rfl

@[simp]
theorem pair_run (first : TotalAlgorithm Input Middle)
    (second : TotalAlgorithm Input Output) (input : Input) :
    (first.pair second).run input =
      (first.run input, second.run input) :=
  rfl

end TotalAlgorithm

/-- A proof-producing decision procedure for a predicate.

The Boolean result is computational data; `correct` identifies it with the
semantic proposition. -/
structure DecisionAlgorithm (Input : Type u) [Primcodable Input]
    (predicate : Input → Prop) extends TotalAlgorithm Input Bool where
  /-- The Boolean output is true exactly on the predicate. -/
  correct : ∀ input, run input = true ↔ predicate input

namespace DecisionAlgorithm

variable {Input : Type u} [Primcodable Input]
variable {predicate : Input → Prop}

/-- Exhaustive finite-table decision procedure for a decidable predicate on
a finite primcodable input type.  Its purpose is proof-level effectiveness
of finite toy classifiers, not a polynomial-time conclusion. -/
def ofFinite [Finite Input] [DecidablePred predicate] :
    DecisionAlgorithm Input predicate where
  run input := decide (predicate input)
  computable :=
    (Primrec.dom_finite
      (fun input : Input => decide (predicate input))).to_comp
  correct _ :=
    decide_eq_true_iff

/-- A certified decision algorithm supplies a `Decidable` instance for each
input proposition without classical choice. -/
def decidable (algorithm : DecisionAlgorithm Input predicate)
    (input : Input) : Decidable (predicate input) :=
  if h : algorithm.run input = true then
    isTrue ((algorithm.correct input).mp h)
  else
    isFalse fun hpredicate =>
      h ((algorithm.correct input).mpr hpredicate)

end DecisionAlgorithm

end Undec.Core.Holant.Algorithm
