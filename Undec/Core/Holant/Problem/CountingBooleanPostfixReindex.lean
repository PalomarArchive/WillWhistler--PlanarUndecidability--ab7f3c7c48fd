module

public import Undec.Core.Holant.Problem.CountingBooleanPostfixSize
public import Undec.Core.Holant.Problem.CountingBooleanExpressionRelation
public import Undec.Core.Holant.Complexity.Structured.FramedListMap
public import Undec.Core.Holant.Complexity.Structured.Natural
public import Undec.Core.Holant.Complexity.Structured.Conditional

/-!
# Physical renaming of postfix input-wire tokens

Reindexing a Boolean expression changes only operands of tag-2 input
tokens. A supplied standard-TM2 program for the numeric wire map can
therefore be lifted to a complete physical token-stream transformer.
The map must still be checked separately against any particular typed
wire embedding used by the tableau formula.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.BooleanExpression.PostfixReindex

open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "T" => prodBitEncoding N N

/-- Total numeric token-level renaming. Non-input tokens remain exactly
the same, including malformed tags and unused operands. -/
def mapInputToken (wire : ℕ → ℕ) (token : ℕ × ℕ) :
    ℕ × ℕ :=
  if token.1 = 2 then (2, wire token.2) else token

/-- The exact syntactic action of `BooleanExpression.reindex` on
postfix tokens, under an extension of its finite wire map. -/
theorem postfixTokens_reindex
    {inputs outputs : ℕ}
    (wire : Fin inputs → Fin outputs)
    (numericWire : ℕ → ℕ)
    (hwire : ∀ index : Fin inputs,
      numericWire index.val = (wire index).val)
    (expr : BooleanExpression inputs) :
    BooleanExpression.postfixTokens (expr.reindex wire) =
      (BooleanExpression.postfixTokens expr).map
        (mapInputToken numericWire) := by
  induction expr with
  | falseExpr | trueExpr => rfl
  | input index =>
      simp [BooleanExpression.postfixTokens,
        BooleanExpression.reindex, mapInputToken,
        hwire index]
  | neg child ih =>
      simp [BooleanExpression.postfixTokens,
        BooleanExpression.reindex, ih,
        mapInputToken]
  | conj first second ihFirst ihSecond =>
      simp [BooleanExpression.postfixTokens,
        BooleanExpression.reindex, ihFirst,
        ihSecond, mapInputToken]

/-- One physical token transformation from a physical numeric wire
map. The tag test is computed on the framed input pair. -/
noncomputable def tokenProgram
    (wire : Program ℕ ℕ N N) :
    Program (ℕ × ℕ) (ℕ × ℕ) T T := by
  let tag : Program _ _ T N := projectFirst N N
  let operand : Program _ _ T N := projectSecond N N
  let mapped := tag.fanout (wire.comp operand)
  let isInput := Undec.Core.Holant.Complexity.Structured.equal.comp
    (tag.fanout (constant T N 2))
  exact ((selectByBool T).comp
    (isInput.fanout
      (mapped.fanout (Program.identity T)))).transport
        (mapInputToken wire.run)
        (by
          intro token
          rcases token with ⟨code, index⟩
          by_cases h : code = 2
          · subst code
            simp [mapInputToken, isInput, mapped,
              tag, operand]
          · simp [mapInputToken, isInput, mapped,
              tag, operand, h])

@[simp] theorem tokenProgram_run
    (wire : Program ℕ ℕ N N)
    (token : ℕ × ℕ) :
    (tokenProgram wire).run token =
      mapInputToken wire.run token := rfl

/-- Apply the physical wire map to every framed token. -/
noncomputable def streamProgram
    (wire : Program ℕ ℕ N N) :
    Program (List (ℕ × ℕ)) (List (ℕ × ℕ))
      (listBitEncoding T) (listBitEncoding T) :=
  mapFramedList (tokenProgram wire)

@[simp] theorem streamProgram_run
    (wire : Program ℕ ℕ N N)
    (tokens : List (ℕ × ℕ)) :
    (streamProgram wire).run tokens =
      tokens.map (mapInputToken wire.run) := rfl

/-- A checked physical wire map produces exactly the tokens of a
reindexed typed Boolean expression. -/
theorem streamProgram_reindex
    {inputs outputs : ℕ}
    (wire : Fin inputs → Fin outputs)
    (numericWire : Program ℕ ℕ N N)
    (hwire : ∀ index : Fin inputs,
      numericWire.run index.val = (wire index).val)
    (expr : BooleanExpression inputs) :
    (streamProgram numericWire).run
        (BooleanExpression.postfixTokens expr) =
      BooleanExpression.postfixTokens
        (expr.reindex wire) := by
  rw [streamProgram_run,
    postfixTokens_reindex wire numericWire.run hwire]

end Undec.Core.Holant.Problem.BooleanExpression.PostfixReindex
