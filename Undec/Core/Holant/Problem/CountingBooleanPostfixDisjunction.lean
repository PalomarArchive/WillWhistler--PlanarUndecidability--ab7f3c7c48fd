module

public import Undec.Core.Holant.Problem.CountingBooleanPostfixConjunction
public import Undec.Core.Holant.Complexity.Structured.FramedListMap

/-!
# Physical postfix assembly for finite disjunctions

The fixed finite lookup tables in the verifier use `bigOr` over
one-hot terms. This program assembles their postfix streams from
supplied framed term streams. It is a direct source-printer component:
the number of terms is paid for by their physical frames.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.BooleanExpression.PostfixDisjunction

open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "T" => prodBitEncoding N N
local notation "L" => listBitEncoding T
local notation "R" => listBitEncoding L

local notation "negToken" => ((3, 0) : ℕ × ℕ)
local notation "conjToken" => ((4, 0) : ℕ × ℕ)
local notation "falseToken" => ((0, 0) : ℕ × ℕ)

/-- Exact postfix tokens of the derived disjunction. -/
theorem postfixTokens_disj
    {inputs : ℕ}
    (first second : BooleanExpression inputs) :
    (BooleanExpression.disj first second).postfixTokens =
      first.postfixTokens ++ [negToken] ++
        second.postfixTokens ++
          [negToken, conjToken, negToken] := by
  simp [BooleanExpression.disj,
    BooleanExpression.postfixTokens, List.append_assoc]

/-- Exact numeric stream emitted for a finite `bigOr`. -/
def assembledTokens (streams : List (List (ℕ × ℕ))) :
    List (ℕ × ℕ) :=
  (streams.map (· ++ [negToken])).flatten ++
    [falseToken] ++
      (List.replicate streams.length
        [negToken, conjToken, negToken]).flatten

/-- The recursive Boolean disjunction agrees with the flattened
postfix layout. -/
theorem postfixTokens_bigOr
    {inputs : ℕ} (terms : List (BooleanExpression inputs)) :
    (BooleanExpression.bigOr terms).postfixTokens =
      assembledTokens
        (terms.map BooleanExpression.postfixTokens) := by
  induction terms with
  | nil => rfl
  | cons term terms ih =>
      simp only [BooleanExpression.bigOr,
        List.map_cons, List.length_cons,
        assembledTokens] at ih ⊢
      rw [postfixTokens_disj, ih]
      rw [List.replicate_add]
      simp [List.flatten_append, List.append_assoc]

/-- Add the fixed negation token to one term stream. -/
noncomputable def appendNeg :
    Program (List (ℕ × ℕ)) (List (ℕ × ℕ)) L L :=
  (appendFramedList T).comp
    ((Program.identity L).fanout
      (constant L L [negToken]))

@[simp] theorem appendNeg_run
    (stream : List (ℕ × ℕ)) :
    appendNeg.run stream = stream ++ [negToken] := rfl

/-- Standard-TM2 assembler for a complete finite `bigOr` stream. -/
noncomputable def program :
    Program (List (List (ℕ × ℕ))) (List (ℕ × ℕ)) R L := by
  let prefixed : Program _ _ R R := mapFramedList appendNeg
  let flattened : Program _ _ R L :=
    (flattenFramedList T).comp prefixed
  let base : Program _ _ R L :=
    constant R L [falseToken]
  let length : Program _ _ R unaryNatBitEncoding :=
    framedListLengthUnary L
  let marker : Program _ _ R L :=
    constant R L [negToken, conjToken, negToken]
  let repeated : Program _ _ R L :=
    (repeatFramedListByUnary T).comp
      (marker.fanout length)
  let firstJoin : Program _ _ R L :=
    (appendFramedList T).comp
      (flattened.fanout base)
  exact ((appendFramedList T).comp
    (firstJoin.fanout repeated)).transport
      assembledTokens (by
        intro streams
        simp [assembledTokens, firstJoin, repeated,
          flattened, prefixed, marker, base, length]
        congr 1)

@[simp] theorem program_run
    (streams : List (List (ℕ × ℕ))) :
    program.run streams = assembledTokens streams := rfl

/-- Supplied term streams are assembled into the exact `bigOr`
expression stream. -/
theorem program_bigOr
    {inputs : ℕ} (terms : List (BooleanExpression inputs)) :
    program.run (terms.map BooleanExpression.postfixTokens) =
      (BooleanExpression.bigOr terms).postfixTokens := by
  rw [program_run, postfixTokens_bigOr]

end Undec.Core.Holant.Problem.BooleanExpression.PostfixDisjunction
