module

public import Undec.Core.Holant.Problem.CountingOneInThreeCNF
public import Undec.Core.Holant.Problem.CountingCircuitFieldsSerializer

/-!
# Source-paid public word for positive one-in-three formulas

The input is a unary-paid variable count and a canonical framed list of
numeric clause triples. The checked TM2 writes exactly the official
`PositiveOneInThreeCNF.encode` word. In particular, the three indices of
one clause are occurrences, even when equal.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.OneInThreeWordProgram

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "U" => ThreeCNF.bitizedUnaryCountEncoding
local notation "B" => alphabetWordBitEncoding
local notation "Triple" => prodBitEncoding N (prodBitEncoding N N)
local notation "Rows" => listBitEncoding Triple
local notation "Fields" => prodBitEncoding U Rows

/-- One clause is serialized as the official nested pair of natural
indices, with no implicit distinctness requirement. -/
noncomputable def clauseWord :
    Program (ℕ × ℕ × ℕ) (List Alphabet) Triple B :=
  CircuitFieldsSerializer.pairWords.comp
    (CircuitFieldsSerializer.naturalWord.parallel
      (CircuitFieldsSerializer.pairWords.comp
        (CircuitFieldsSerializer.naturalWord.parallel
          CircuitFieldsSerializer.naturalWord)))

@[simp] theorem clauseWord_run (a b c : ℕ) :
    clauseWord.run (a, b, c) =
      encodePair encodeNat (encodePair encodeNat encodeNat)
        (a, b, c) := rfl

/-- A framed clause list becomes the exact official list word. -/
noncomputable def clausesWord :
    Program (List (ℕ × ℕ × ℕ)) (List Alphabet) Rows B :=
  (statementWordListSerializerProgram.comp
    (mapFramedList clauseWord)).transport
      (encodeList (fun clause =>
        encodePair encodeNat (encodePair encodeNat encodeNat)
          clause))
      (by intro clauses
          have hword (clause : ℕ × ℕ × ℕ) :
              clauseWord.run clause =
                encodePair encodeNat (encodePair encodeNat encodeNat)
                  clause := by rcases clause with ⟨a, b, c⟩; rfl
          simp [statementWordListSerializerProgram,
            encodeList, List.flatMap_map, hword])

@[simp] theorem clausesWord_run
    (clauses : List (ℕ × ℕ × ℕ)) :
    clausesWord.run clauses =
      encodeList (fun clause =>
        encodePair encodeNat (encodePair encodeNat encodeNat)
          clause) clauses := rfl

/-- Complete public formula writer with the unary variable count
physically paid for in the input representation. -/
noncomputable def word :
    Program (ℕ × List (ℕ × ℕ × ℕ))
      (List Alphabet) Fields B :=
  CircuitFieldsSerializer.pairWords.comp
    (CircuitFieldsSerializer.unaryWord.parallel clausesWord)

@[simp] theorem word_run (n : ℕ)
    (clauses : List (ℕ × ℕ × ℕ)) :
    word.run (n, clauses) =
      encodePair ThreeCNF.encodeUnaryCount
        (encodeList (fun clause =>
          encodePair encodeNat (encodePair encodeNat encodeNat)
            clause)) (n, clauses) := rfl

/-- Erase the finite-bound proofs from a typed clause without
changing its three public index values. -/
def rawClause {n : ℕ}
    (clause : Fin n × Fin n × Fin n) : ℕ × ℕ × ℕ :=
  (clause.1.val, clause.2.1.val, clause.2.2.val)

/-- The writer's output is the exact official word of every typed
formula, with its unary count supplied. -/
theorem word_typed (formula : PositiveOneInThreeCNF) :
    word.run (formula.varCount,
      formula.clauses.map rawClause) = formula.encode := by
  simp [word_run, PositiveOneInThreeCNF.encode,
    encodePair, encodeList, List.flatMap_map,
    PositiveOneInThreeCNF.encodeClause, rawClause]

/-- The semantic writer has a standard polynomial-time TM2 with
literal statement-alphabet output. Its input count is source-paid unary. -/
theorem word_public_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      (Fields).encode (id : List Alphabet → List Alphabet)
      word.run) := by
  obtain ⟨constant, exponent, hbound⟩ := word.outputSize
  let bound : Polynomial ℕ :=
    Polynomial.C constant * (Polynomial.X + 1) ^ exponent
  have hmiddle (fields : ℕ × List (ℕ × ℕ × ℕ)) :
      ((B).encode (word.run fields)).length ≤
        bound.eval ((Fields).encode fields).length := by
    simpa [bound, BitEncoding.size,
      Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_pow] using hbound fields
  have hwitness := tm2Polytime_comp_of_output_length
    word.polytime
    ⟨AlphabetDecodeMachine.unbitizeAnyWitness id⟩
    bound hmiddle
  simpa [Function.comp_def] using hwitness

end Undec.Core.Holant.Problem.OneInThreeWordProgram
