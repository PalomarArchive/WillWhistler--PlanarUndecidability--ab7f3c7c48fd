module

public import Undec.Core.Holant.Problem.CountingExactThreeRawCNFSerializer

/-!
# Formula wrapper around the checked exact-three clause-table writer

The variable count enters in its public unary representation. Its exact
symbol word is retained while the canonically framed numeric clause table
is padded and serialized. The machine builds the official pair punctuation
and then decodes the three-bit output to literal Γ′ symbols. The output is
the no-empty-clause branch of `rawExactCNFWord`; empty-clause detection and
the public formula input parser remain separate.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.ThreeCNF

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

theorem encodeUnaryCount_injective :
    Function.Injective encodeUnaryCount := by
  intro first second h
  have hlength := congrArg List.length h
  simpa [encodeUnaryCount] using hlength

/-- The public unary-count word, with each Γ′ symbol represented by three
Boolean bits. This is the appropriate count input after public pair
unpacking; no binary-to-unary expansion is assumed. -/
noncomputable abbrev bitizedUnaryCountEncoding : BitEncoding ℕ :=
  bitizedEncoding encodeUnaryCount encodeUnaryCount_injective

private def rawFormulaPairStatementWord
    (fields : ℕ × List Alphabet) : List Alphabet :=
  encodePair encodeUnaryCount id fields

private noncomputable def rawFormulaPairWitness :
    Turing.TM2ComputableInPolyTime
      (prodBitEncoding bitizedUnaryCountEncoding
        alphabetWordBitEncoding).encode
      alphabetWordBitEncoding.encode
      rawFormulaPairStatementWord where
  tm := RecoveryPairMachine.pairWitness.tm
  inputAlphabet := RecoveryPairMachine.pairWitness.inputAlphabet
  outputAlphabet := RecoveryPairMachine.pairWitness.outputAlphabet
  time := RecoveryPairMachine.pairWitness.time
  outputsFun fields := by
    rcases fields with ⟨count, tableWord⟩
    have h := RecoveryPairMachine.pairWitness.outputsFun
      (encodeUnaryCount count, tableWord)
    have hword :
        encodePair id id (encodeUnaryCount count, tableWord) =
          rawFormulaPairStatementWord (count, tableWord) := by
      simp [rawFormulaPairStatementWord, encodePair]
    simp only [id_eq] at h
    rw [hword] at h
    simpa [rawFormulaPairStatementWord,
      bitizedUnaryCountEncoding, bitizedEncoding_encode,
      alphabetWordBitEncoding, prodBitEncoding_encode] using h

private theorem rawFormulaPair_outputSize :
    PolynomialOutputSize
      (prodBitEncoding bitizedUnaryCountEncoding
        alphabetWordBitEncoding)
      alphabetWordBitEncoding rawFormulaPairStatementWord := by
  refine ⟨9, 1, ?_⟩
  intro fields
  have hpair := encodePair_length encodeUnaryCount id fields
  simp only [rawFormulaPairStatementWord,
    alphabetWordBitEncoding_size, prodBitEncoding_size,
    bitizedUnaryCountEncoding, bitizedEncoding_size, pow_one]
  simp only [id_eq] at hpair ⊢
  omega

private noncomputable def rawFormulaPairProgram :
    Program (ℕ × List Alphabet) (List Alphabet)
      (prodBitEncoding bitizedUnaryCountEncoding
        alphabetWordBitEncoding)
      alphabetWordBitEncoding where
  run := rawFormulaPairStatementWord
  outputSize := rawFormulaPair_outputSize
  polytime := ⟨rawFormulaPairWitness⟩

/-- Serialize an unmodified numeric clause table into the exact public
three-CNF word, retaining the supplied unary variable count. Unlike
the exactification writer below, this performs no clause padding. -/
@[no_expose]
noncomputable def rawFormulaSerializerProgram :
    Program (ℕ × List (List (ℕ × Bool))) (List Alphabet)
      (prodBitEncoding bitizedUnaryCountEncoding
        (listBitEncoding (listBitEncoding
          rawLiteralBitEncoding)))
      alphabetWordBitEncoding :=
  (rawFormulaPairProgram.comp
    ((Program.identity bitizedUnaryCountEncoding).parallel
      rawClauseTableSerializerProgram)).transport
    (fun fields => encodePair encodeUnaryCount
      (encodeList (encodeList rawLiteralStatementWord)) fields)
    (by intro fields; rcases fields with ⟨count, clauses⟩; rfl)

@[simp] theorem rawFormulaSerializerProgram_run
    (count : ℕ) (clauses : List (List (ℕ × Bool))) :
    rawFormulaSerializerProgram.run (count, clauses) =
      encodePair encodeUnaryCount
        (encodeList (encodeList rawLiteralStatementWord))
        (count, clauses) := by rfl

/-- Checked formula writer for the normal branch, starting from a bitized
public unary count and a canonical bit-framed numeric clause table. -/
@[no_expose]
noncomputable def paddedRawFormulaSerializerProgram :
    Program (ℕ × List (List (ℕ × Bool))) (List Alphabet)
      (prodBitEncoding bitizedUnaryCountEncoding
        (listBitEncoding (listBitEncoding
          rawLiteralBitEncoding)))
      alphabetWordBitEncoding :=
  (rawFormulaPairProgram.comp
    ((Program.identity bitizedUnaryCountEncoding).parallel
      paddedRawClauseTableSerializerProgram)).transport
    (fun fields => encodePair encodeUnaryCount
      (encodeList (encodeList rawLiteralStatementWord))
      (fields.1, fields.2.map padRawClause))
    (by intro fields; rcases fields with ⟨count, clauses⟩; rfl)

@[simp] theorem paddedRawFormulaSerializerProgram_run
    (count : ℕ) (clauses : List (List (ℕ × Bool))) :
    paddedRawFormulaSerializerProgram.run (count, clauses) =
      encodePair encodeUnaryCount
        (encodeList (encodeList rawLiteralStatementWord))
        (count, clauses.map padRawClause) := by rfl

/-- With no empty source clause, the checked writer's word is exactly
the raw parsimonious exact-three formula word. -/
theorem paddedRawFormulaSerializerProgram_run_eq_rawExactCNFWord
    (count : ℕ) (clauses : List (List (ℕ × Bool)))
    (hnoEmpty : [] ∉ clauses) :
    paddedRawFormulaSerializerProgram.run (count, clauses) =
      rawExactCNFWord count clauses := by
  have hword : rawLiteralStatementWord =
      encodePair encodeNat encodeBool := rfl
  simp [rawExactCNFWord, hnoEmpty,
    paddedRawFormulaSerializerProgram_run, hword]

/-- Standard polynomial-time output in the literal Γ′ alphabet for the
normal branch, still with a canonical framed numeric clause-table input. -/
theorem paddedRawFormulaPublic_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      (prodBitEncoding bitizedUnaryCountEncoding
        (listBitEncoding (listBitEncoding
          rawLiteralBitEncoding))).encode
      (id : List Alphabet → List Alphabet)
      (fun fields : ℕ × List (List (ℕ × Bool)) =>
        encodePair encodeUnaryCount
          (encodeList (encodeList rawLiteralStatementWord))
          (fields.1, fields.2.map padRawClause))) := by
  obtain ⟨constant, exponent, hbound⟩ :=
    paddedRawFormulaSerializerProgram.outputSize
  let bound : Polynomial ℕ :=
    Polynomial.C constant * (Polynomial.X + 1) ^ exponent
  have hmiddle (fields : ℕ × List (List (ℕ × Bool))) :
      (alphabetWordBitEncoding.encode
        (paddedRawFormulaSerializerProgram.run fields)).length ≤
      bound.eval
        ((prodBitEncoding bitizedUnaryCountEncoding
          (listBitEncoding (listBitEncoding
            rawLiteralBitEncoding))).encode fields).length := by
    simpa [bound, BitEncoding.size,
      Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_pow] using hbound fields
  have hwitness := tm2Polytime_comp_of_output_length
    paddedRawFormulaSerializerProgram.polytime
    ⟨AlphabetDecodeMachine.unbitizeAnyWitness id⟩
    bound hmiddle
  have hfun : paddedRawFormulaSerializerProgram.run =
      (fun fields : ℕ × List (List (ℕ × Bool)) =>
        encodePair encodeUnaryCount
          (encodeList (encodeList rawLiteralStatementWord))
          (fields.1, fields.2.map padRawClause)) :=
    funext fun fields => by
      rcases fields with ⟨count, clauses⟩
      exact paddedRawFormulaSerializerProgram_run count clauses
  rw [hfun] at hwitness
  simpa [Function.comp_def] using hwitness

end Undec.Core.Holant.Problem.ThreeCNF
