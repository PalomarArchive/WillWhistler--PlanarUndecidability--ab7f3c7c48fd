module

public import Undec.Core.Holant.Problem.CountingBooleanFiniteLookupPostfixProgram
public import Undec.Core.Holant.Problem.CountingBooleanExpressionRelation
public import Undec.Core.Holant.Complexity.Structured.FramedListFlatten

/-!
# Physical postfix constructors for conditional and equality

The local TM2 transition formula uses conditionals to select a fixed
machine label and equality to compare the predicted bit with the next
row. Both constructors duplicate some input streams. A fixed family of
structured programs prints those copies, then physically flattens the
framed family.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.BooleanExpression.PostfixConditionalEquality

open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "T" => prodBitEncoding N N
local notation "L" => listBitEncoding T
local notation "P" => prodBitEncoding L L
local notation "Q" => prodBitEncoding P L

/-- Physically concatenate a construction-time fixed family of token
stream programs. -/
noncomputable def concatenate
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (pieces : List (Program Context (List (ℕ × ℕ))
      contextEncoding L)) :
    Program Context (List (ℕ × ℕ)) contextEncoding L :=
  (flattenFramedList T).comp
    (listFixedPrograms contextEncoding L pieces)

@[simp] theorem concatenate_run
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (pieces : List (Program Context (List (ℕ × ℕ))
      contextEncoding L)) (context : Context) :
    (concatenate contextEncoding pieces).run context =
      (pieces.map fun piece => piece.run context).flatten := by
  simp [concatenate]

/-- Exact postfix layout of a derived Boolean conditional. -/
theorem postfixTokens_cond
    {inputs : ℕ}
    (test thenBranch elseBranch : BooleanExpression inputs) :
    (BooleanExpression.cond test thenBranch
      elseBranch).postfixTokens =
      test.postfixTokens ++ thenBranch.postfixTokens ++
        [(4, 0), (3, 0)] ++
          test.postfixTokens ++ [(3, 0)] ++
            elseBranch.postfixTokens ++
              [(4, 0), (3, 0), (4, 0), (3, 0)] := by
  simp [BooleanExpression.cond,
    BooleanExpression.disj,
    BooleanExpression.postfixTokens,
    List.append_assoc]

/-- Exact postfix layout of Boolean equality. -/
theorem postfixTokens_equal
    {inputs : ℕ}
    (first second : BooleanExpression inputs) :
    (BooleanExpression.equal first second).postfixTokens =
      first.postfixTokens ++ second.postfixTokens ++
        [(4, 0), (3, 0)] ++
          first.postfixTokens ++ [(3, 0)] ++
            second.postfixTokens ++
              [(3, 0), (4, 0), (3, 0), (4, 0), (3, 0)] := by
  simp [BooleanExpression.equal,
    BooleanExpression.disj,
    BooleanExpression.postfixTokens,
    List.append_assoc]

/-- Packet `(test, then, else)` for the conditional assembler. -/
abbrev ConditionalPacket :=
  (List (ℕ × ℕ) × List (ℕ × ℕ)) × List (ℕ × ℕ)

/-- Print a derived conditional from its three supplied streams. -/
noncomputable def conditional :
    Program ConditionalPacket (List (ℕ × ℕ)) Q L := by
  let head : Program _ _ Q P := projectFirst P L
  let test : Program _ _ Q L :=
    (projectFirst L L).comp head
  let thenBranch : Program _ _ Q L :=
    (projectSecond L L).comp head
  let elseBranch : Program _ _ Q L := projectSecond P L
  let early := constant Q L [(4, 0), (3, 0)]
  let neg := constant Q L [(3, 0)]
  let late := constant Q L
    [(4, 0), (3, 0), (4, 0), (3, 0)]
  exact (concatenate Q
    [test, thenBranch, early, test, neg,
      elseBranch, late]).transport
        (fun packet =>
          packet.1.1 ++ packet.1.2 ++
            [(4, 0), (3, 0)] ++
              packet.1.1 ++ [(3, 0)] ++
                packet.2 ++
                  [(4, 0), (3, 0), (4, 0), (3, 0)])
        (by intro packet
            simp [concatenate, head, test,
              thenBranch, elseBranch, early,
              neg, late, List.append_assoc])

@[simp] theorem conditional_run (packet : ConditionalPacket) :
    conditional.run packet =
      packet.1.1 ++ packet.1.2 ++
        [(4, 0), (3, 0)] ++
          packet.1.1 ++ [(3, 0)] ++
            packet.2 ++
              [(4, 0), (3, 0), (4, 0), (3, 0)] := rfl

theorem conditional_tokens
    {inputs : ℕ}
    (test thenBranch elseBranch : BooleanExpression inputs) :
    conditional.run
        ((test.postfixTokens, thenBranch.postfixTokens),
          elseBranch.postfixTokens) =
      (BooleanExpression.cond test thenBranch
        elseBranch).postfixTokens := by
  rw [conditional_run, postfixTokens_cond]

/-- Print Boolean equality from two supplied expression streams. -/
noncomputable def equality :
    Program (List (ℕ × ℕ) × List (ℕ × ℕ))
      (List (ℕ × ℕ)) P L := by
  let first : Program _ _ P L := projectFirst L L
  let second : Program _ _ P L := projectSecond L L
  let early := constant P L [(4, 0), (3, 0)]
  let neg := constant P L [(3, 0)]
  let late := constant P L
    [(3, 0), (4, 0), (3, 0), (4, 0), (3, 0)]
  exact (concatenate P
    [first, second, early, first, neg,
      second, late]).transport
        (fun pair =>
          pair.1 ++ pair.2 ++
            [(4, 0), (3, 0)] ++
              pair.1 ++ [(3, 0)] ++
                pair.2 ++
                  [(3, 0), (4, 0), (3, 0), (4, 0), (3, 0)])
        (by intro pair
            simp [concatenate, first, second,
              early, neg, late, List.append_assoc])

@[simp] theorem equality_run
    (first second : List (ℕ × ℕ)) :
    equality.run (first, second) =
      first ++ second ++ [(4, 0), (3, 0)] ++
        first ++ [(3, 0)] ++ second ++
          [(3, 0), (4, 0), (3, 0), (4, 0), (3, 0)] := rfl

theorem equality_tokens
    {inputs : ℕ}
    (first second : BooleanExpression inputs) :
    equality.run
        (first.postfixTokens, second.postfixTokens) =
      (BooleanExpression.equal first second).postfixTokens := by
  rw [equality_run, postfixTokens_equal]

end Undec.Core.Holant.Problem.BooleanExpression.PostfixConditionalEquality
