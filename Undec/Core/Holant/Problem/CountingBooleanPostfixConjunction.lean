module

public import Undec.Core.Holant.Problem.CountingTableauPostfixWireMaps
public import Undec.Core.Holant.Complexity.Structured.FramedListFlatten
public import Undec.Core.Holant.Complexity.Structured.FramedListRepeat
public import Undec.Core.Holant.Complexity.Structured.FramedListAppend
public import Undec.Core.Holant.Complexity.Structured.UnaryBoundedConversion

/-!
# Physical postfix assembly for finite conjunctions

The recursive `bigAnd` expression has a simple postfix stream:
all term streams concatenated, one true-constant token, and one
conjunction token per term. A physical machine flattens the supplied
framed streams, derives the repeat count directly from their frames,
and appends the markers. No binary count is trusted to pay for unary
output.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.BooleanExpression.PostfixConjunction

open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "T" => prodBitEncoding N N
local notation "L" => listBitEncoding T
local notation "R" => listBitEncoding L

/-- Numeric token stream specified by the physical big-conjunction
assembler. -/
def assembledTokens (streams : List (List (ℕ × ℕ))) :
    List (ℕ × ℕ) :=
  streams.flatten ++ [(1, 0)] ++
    List.replicate streams.length (4, 0)

/-- The recursive Boolean big-conjunction agrees with the flattened
postfix layout. -/
theorem postfixTokens_bigAnd
    {inputs : ℕ} (terms : List (BooleanExpression inputs)) :
    (BooleanExpression.bigAnd terms).postfixTokens =
      assembledTokens (terms.map BooleanExpression.postfixTokens) := by
  induction terms with
  | nil =>
      rfl
  | cons term terms ih =>
      simp only [BooleanExpression.bigAnd,
        BooleanExpression.postfixTokens,
        List.map_cons, List.flatten_cons,
        List.length_cons, assembledTokens] at ih ⊢
      rw [ih]
      rw [List.replicate_add]
      simp [List.append_assoc]

/-- A finite standard-TM2 program for flattening, writing the true
base case, and writing one conjunction token per supplied stream. -/
noncomputable def program :
    Program (List (List (ℕ × ℕ))) (List (ℕ × ℕ)) R L := by
  let flatten : Program _ _ R L := flattenFramedList T
  let length : Program _ _ R unaryNatBitEncoding :=
    framedListLengthUnary L
  let base : Program _ _ R L := constant R L [(1, 0)]
  let marker : Program _ _ R L := constant R L [(4, 0)]
  let repeated : Program _ _ R L :=
    (repeatFramedListByUnary T).comp
      (marker.fanout length)
  let prefixProgram : Program _ _ R L :=
    (appendFramedList T).comp (flatten.fanout base)
  exact ((appendFramedList T).comp
    (prefixProgram.fanout repeated)).transport
      assembledTokens
      (by
        intro streams
        simp [assembledTokens, repeated, prefixProgram,
          flatten, base, marker, length])

@[simp] theorem program_run
    (streams : List (List (ℕ × ℕ))) :
    program.run streams = assembledTokens streams := rfl

/-- On actual expression term streams, the physical machine prints
exactly the compiler's `bigAnd` postfix stream. -/
theorem program_bigAnd
    {inputs : ℕ} (terms : List (BooleanExpression inputs)) :
    program.run (terms.map BooleanExpression.postfixTokens) =
      (BooleanExpression.bigAnd terms).postfixTokens := by
  rw [program_run, postfixTokens_bigAnd]

end Undec.Core.Holant.Problem.BooleanExpression.PostfixConjunction
