module

public import Undec.Core.Holant.Problem.CountingExactThreeRawCNFProgram
public import Undec.Core.Holant.Bridge.ChallengeRowSerializer
public import Undec.Core.Holant.Bridge.ChallengeAlphabetDecodeMachine
public import Undec.Core.Holant.Complexity.Structured.Finite
public import Undec.Core.Holant.Complexity.Structured.FramedListMap
public import Undec.Core.Holant.Complexity.TM2.Composition

/-!
# Public clause-table serializer for exact-three CNF

This composes the checked literal pair machine with two levels of the
generic framed-list serializer. The input is a canonically bit-framed
numeric clause table; the output is the three-bit representation of its
exact public Γ′ table word. Conversion of the final three-bit word to
literal Γ′ symbols, and the full formula input parser, are separate.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.ThreeCNF

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

private noncomputable abbrev bitizedBoolEncoding : BitEncoding Bool :=
  bitizedEncoding encodeBool encodeBool_injective

/-- A finite lookup converts the canonical Boolean bit to the three-bit
statement-symbol representation. -/
private noncomputable def boolToBitizedProgram :
    Program Bool Bool boolBitEncoding bitizedBoolEncoding :=
  ofFiniteDomain boolBitEncoding bitizedBoolEncoding id

/-- Exact public word of one raw numbered, signed literal. -/
def rawLiteralStatementWord (literal : ℕ × Bool) :
    List Alphabet :=
  encodePair encodeNat encodeBool literal

private noncomputable def rawLiteralPairWitness :
    Turing.TM2ComputableInPolyTime
      (prodBitEncoding bitizedNaturalEncoding
        bitizedBoolEncoding).encode
      alphabetWordBitEncoding.encode
      rawLiteralStatementWord where
  tm := RecoveryPairMachine.pairWitness.tm
  inputAlphabet := RecoveryPairMachine.pairWitness.inputAlphabet
  outputAlphabet := RecoveryPairMachine.pairWitness.outputAlphabet
  time := RecoveryPairMachine.pairWitness.time
  outputsFun literal := by
    rcases literal with ⟨number, sign⟩
    have h := RecoveryPairMachine.pairWitness.outputsFun
      (encodeNat number, encodeBool sign)
    have hword :
        encodePair id id (encodeNat number, encodeBool sign) =
          rawLiteralStatementWord (number, sign) := by
      simp [encodePair, rawLiteralStatementWord]
    simp only [id_eq] at h
    rw [hword] at h
    simpa [rawLiteralStatementWord,
      bitizedNaturalEncoding, bitizedBoolEncoding,
      bitizedEncoding_encode, alphabetWordBitEncoding,
      prodBitEncoding_encode] using h

private theorem rawLiteralPair_outputSize :
    PolynomialOutputSize
      (prodBitEncoding bitizedNaturalEncoding
        bitizedBoolEncoding)
      alphabetWordBitEncoding rawLiteralStatementWord := by
  refine ⟨9, 1, ?_⟩
  intro literal
  have hpair := encodePair_length encodeNat encodeBool literal
  simp only [rawLiteralStatementWord,
    alphabetWordBitEncoding_size,
    prodBitEncoding_size,
    bitizedNaturalEncoding, bitizedBoolEncoding,
    bitizedEncoding_size, pow_one]
  omega

/-- Canonical Boolean literal bits to the exact bitized public pair
word, using the finite pair punctuation machine. -/
@[no_expose]
noncomputable def rawLiteralSerializerProgram :
    Program (ℕ × Bool) (List Alphabet)
      rawLiteralBitEncoding alphabetWordBitEncoding :=
  ({ run := rawLiteralStatementWord
     outputSize := rawLiteralPair_outputSize
     polytime := ⟨rawLiteralPairWitness⟩ } :
    Program (ℕ × Bool) (List Alphabet)
      (prodBitEncoding bitizedNaturalEncoding
        bitizedBoolEncoding)
      alphabetWordBitEncoding).comp
    (naturalToBitizedProgram.parallel boolToBitizedProgram)

@[simp] theorem rawLiteralSerializerProgram_run
    (literal : ℕ × Bool) :
    rawLiteralSerializerProgram.run literal =
      rawLiteralStatementWord literal := by
  rcases literal with ⟨number, sign⟩
  rfl

/-- One canonical bit-framed clause becomes its exact public list word,
represented in three-bit statement symbols. -/
noncomputable def rawClauseSerializerProgram :
    Program (List (ℕ × Bool)) (List Alphabet)
      (listBitEncoding rawLiteralBitEncoding)
      alphabetWordBitEncoding :=
  (statementWordListSerializerProgram.comp
    (mapFramedList rawLiteralSerializerProgram)).transport
      (encodeList rawLiteralStatementWord)
      (by intro clause
          simp [statementWordListSerializerProgram,
            rawLiteralSerializerProgram_run,
            encodeList, List.flatMap_map])

@[simp] theorem rawClauseSerializerProgram_run
    (clause : List (ℕ × Bool)) :
    rawClauseSerializerProgram.run clause =
      encodeList rawLiteralStatementWord clause := rfl

/-- Nested use of the same framed-list map writes a complete clause
table's public Γ′ word in the three-bit statement-symbol encoding. -/
noncomputable def rawClauseTableSerializerProgram :
    Program (List (List (ℕ × Bool))) (List Alphabet)
      (listBitEncoding (listBitEncoding rawLiteralBitEncoding))
      alphabetWordBitEncoding :=
  (statementWordListSerializerProgram.comp
    (mapFramedList rawClauseSerializerProgram)).transport
      (encodeList (encodeList rawLiteralStatementWord))
      (by intro clauses
          simp [statementWordListSerializerProgram,
            rawClauseSerializerProgram_run,
            encodeList, List.flatMap_map])

@[simp] theorem rawClauseTableSerializerProgram_run
    (clauses : List (List (ℕ × Bool))) :
    rawClauseTableSerializerProgram.run clauses =
      encodeList (encodeList rawLiteralStatementWord) clauses := rfl

/-- Complete checked framed-bit program for the padded public clause
table, before changing its output alphabet from Boolean triples to Γ′. -/
noncomputable def paddedRawClauseTableSerializerProgram :
    Program (List (List (ℕ × Bool))) (List Alphabet)
      (listBitEncoding (listBitEncoding rawLiteralBitEncoding))
      alphabetWordBitEncoding :=
  (rawClauseTableSerializerProgram.comp
    padRawClauseTableProgram).transport
      (fun clauses =>
        encodeList (encodeList rawLiteralStatementWord)
          (clauses.map padRawClause))
      (by intro clauses; rfl)

@[simp] theorem paddedRawClauseTableSerializerProgram_run
    (clauses : List (List (ℕ × Bool))) :
    paddedRawClauseTableSerializerProgram.run clauses =
      encodeList (encodeList rawLiteralStatementWord)
        (clauses.map padRawClause) := rfl

/-- The checked program also writes literal Γ′ symbols after a finite
three-bit alphabet decoder. This covers the padded table, including empty
rows; the formula-level contradiction branch remains separate. -/
theorem paddedRawClauseTablePublic_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      (listBitEncoding (listBitEncoding
        rawLiteralBitEncoding)).encode
      (id : List Alphabet → List Alphabet)
      (fun clauses : List (List (ℕ × Bool)) =>
        encodeList (encodeList rawLiteralStatementWord)
          (clauses.map padRawClause))) := by
  obtain ⟨constant, exponent, hbound⟩ :=
    paddedRawClauseTableSerializerProgram.outputSize
  let bound : Polynomial ℕ :=
    Polynomial.C constant * (Polynomial.X + 1) ^ exponent
  have hmiddle (clauses : List (List (ℕ × Bool))) :
      (alphabetWordBitEncoding.encode
        (paddedRawClauseTableSerializerProgram.run clauses)).length ≤
      bound.eval
        ((listBitEncoding (listBitEncoding
          rawLiteralBitEncoding)).encode clauses).length := by
    simpa [bound, BitEncoding.size,
      Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_pow] using hbound clauses
  have hwitness := tm2Polytime_comp_of_output_length
    paddedRawClauseTableSerializerProgram.polytime
    ⟨AlphabetDecodeMachine.unbitizeAnyWitness id⟩
    bound hmiddle
  have hfun : paddedRawClauseTableSerializerProgram.run =
      (fun clauses : List (List (ℕ × Bool)) =>
        encodeList (encodeList rawLiteralStatementWord)
          (clauses.map padRawClause)) :=
    funext paddedRawClauseTableSerializerProgram_run
  rw [hfun] at hwitness
  simpa [Function.comp_def] using hwitness

end Undec.Core.Holant.Problem.ThreeCNF
