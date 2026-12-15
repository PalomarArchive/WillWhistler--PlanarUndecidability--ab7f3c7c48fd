module

public import Undec.Core.Holant.Problem.CountingOneInThreeWordProgram
public import Undec.Core.Holant.Complexity.EncodingInjectivityFromTM2
public import Undec.Core.Holant.Bridge.ChallengeGenericListAdapters

/-!
# Injectivity and bracket grammar of public one-in-three fields

The clause word is a nested pair, so its payload contains an inner
closing bracket. A checked deterministic wrapped-list scanner gives
the list encoding’s injectivity directly, avoiding a fragile
single-terminal argument that would ignore the inner bracket.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.OneInThreePublicEncoding

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

/-- One numeric clause in the exact public grammar. -/
def clauseWord (clause : ℕ × ℕ × ℕ) : List Alphabet :=
  encodePair encodeNat (encodePair encodeNat encodeNat) clause

theorem encodeNat_noComma
    (number : ℕ) : .comma ∉ encodeNat number := by
  simp [encodeNat]

theorem naturalPair_injective :
    Function.Injective
      (encodePair encodeNat encodeNat : ℕ × ℕ → List Alphabet) := by
  apply encodePair_injective_of_noComma
    encodeNat encodeNat encodeNat_injective encodeNat_injective
  exact encodeNat_noComma

/-- The three numeric occurrence indices are uniquely encoded. -/
theorem clauseWord_injective : Function.Injective clauseWord := by
  apply encodePair_injective_of_noComma
    encodeNat (encodePair encodeNat encodeNat)
    encodeNat_injective naturalPair_injective
  exact encodeNat_noComma

/-- The nested pair is a complete wrapped bracket word. -/
theorem clauseWord_wrapped (clause : ℕ × ℕ × ℕ) :
    WrappedBracketWord (clauseWord clause) := by
  apply wrapped_encodePair encodeNat (encodePair encodeNat encodeNat)
  · exact bracketWord_encodeNat clause.1
  · exact bracketWord_encodePair encodeNat encodeNat clause.2
      (bracketWord_encodeNat clause.2.1)
      (bracketWord_encodeNat clause.2.2)

/-- Public clause-list word, including the outer brackets. -/
def clauseTableWord (clauses : List (ℕ × ℕ × ℕ)) :
    List Alphabet :=
  encodeList clauseWord clauses

/-- The physical wrapped-list scanner recovers every clause frame,
so two public clause-list words cannot alias. -/
theorem clauseTableWord_injective :
    Function.Injective clauseTableWord := by
  let elementBits := bitizedEncoding clauseWord clauseWord_injective
  let outputBits := listBitEncoding elementBits
  let scanner := Classical.choice
    (statementWrappedListToFramedPolynomialTime
      clauseWord clauseWord_injective clauseWord_wrapped)
  exact input_injective_of_tm2_identity scanner
    outputBits.encode_injective

/-- Unary width and nested clause list in one exact public word. -/
def fieldsWord
    (fields : ℕ × List (ℕ × ℕ × ℕ)) : List Alphabet :=
  encodePair ThreeCNF.encodeUnaryCount clauseTableWord fields

theorem fieldsWord_injective : Function.Injective fieldsWord := by
  apply encodePair_injective_of_noComma
    ThreeCNF.encodeUnaryCount clauseTableWord
    ThreeCNF.encodeUnaryCount_injective
    clauseTableWord_injective
  intro count
  simp [ThreeCNF.encodeUnaryCount]

/-- Exact three-bit Γ′ input encoding of a complete raw public
positive-one-in-three formula word. -/
noncomputable abbrev bitizedFields :
    BitEncoding (ℕ × List (ℕ × ℕ × ℕ)) :=
  bitizedEncoding fieldsWord fieldsWord_injective

end Undec.Core.Holant.Problem.OneInThreePublicEncoding
