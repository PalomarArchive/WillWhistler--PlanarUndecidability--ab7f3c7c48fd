module

public import Undec.Core.Holant.Problem.CountingExactThreeRawCNFFormulaSerializer
public import Undec.Core.Holant.Bridge.PublicPairUnpacker.Run
public import Undec.Core.Holant.Bridge.ChallengeGenericListAdapters
public import Undec.Core.Holant.Bridge.ChallengeNaturalMachine
public import Undec.Core.Holant.Complexity.Structured.OfPolytime

/-!
# Parsing the public raw literal word

This file starts the inverse of the exact-three formula writer. It uses
the finite public pair unpacker to recover a numbered, signed literal,
then converts its components to canonical Boolean encodings. Nested
clause/table parsing is a separate step.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.ThreeCNF

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

private noncomputable abbrev bitizedBoolEncoding : BitEncoding Bool :=
  bitizedEncoding encodeBool encodeBool_injective

private theorem encodeNat_noComma
    (number : ℕ) (symbol : Alphabet)
    (hmem : symbol ∈ encodeNat number) :
    symbol ≠ .comma := by
  obtain ⟨bit, _, rfl⟩ := List.mem_map.mp hmem
  simp

/-- Exact raw literal words are injective. This supplies the decoder for
their bitized semantic representation. -/
theorem rawLiteralStatementWord_injective :
    Function.Injective rawLiteralStatementWord := by
  apply encodePair_injective_of_noComma encodeNat encodeBool
  · exact encodeNat_injective
  · exact encodeBool_injective
  · intro number
    simp [encodeNat]

/-- Three-bit Γ′ word representation of an exact raw literal pair. -/
noncomputable abbrev bitizedRawLiteralEncoding :
    BitEncoding (ℕ × Bool) :=
  bitizedEncoding rawLiteralStatementWord
    rawLiteralStatementWord_injective

private noncomputable def rawLiteralPairUnpackWitness :
    Turing.TM2ComputableInPolyTime
      rawLiteralStatementWord
      (prodBitEncoding bitizedNaturalEncoding
        bitizedBoolEncoding).encode
      (id : ℕ × Bool → ℕ × Bool) :=
  PublicPairUnpacker.pairPolytimeWitness
    encodeNat encodeBool encodeNat_injective
    encodeBool_injective encodeNat_noComma

private noncomputable def bitizedBoolToCanonical :
    Program Bool Bool bitizedBoolEncoding boolBitEncoding :=
  ofFiniteDomain bitizedBoolEncoding boolBitEncoding id

private noncomputable def bitizedNaturalToCanonical :
    Program ℕ ℕ bitizedNaturalEncoding natBitEncoding := by
  have hbound (number : ℕ) :
      (encodeNat number).length ≤
        Polynomial.X.eval
          (bitizedNaturalEncoding.encode number).length := by
    simp [bitizedNaturalEncoding, bitizedEncoding_encode,
      encodeAlphabetWord_length]
    omega
  have hmachine : Nonempty
      (Turing.TM2ComputableInPolyTime
        bitizedNaturalEncoding.encode
        natBitEncoding.encode
        (id : ℕ → ℕ)) := by
    simpa [Function.comp_def] using
      (tm2Polytime_comp_of_output_length
        ⟨AlphabetDecodeMachine.unbitizeInputWitness
          encodeNat encodeNat_injective⟩
        ⟨statementToNaturalPolytimeWitness⟩
        Polynomial.X hbound)
  exact Program.ofPolytime
    bitizedNaturalEncoding natBitEncoding id hmachine

/-- Parse one bitized official literal word into the canonical Boolean
product of its raw number and sign, using only finite TM2 machines. -/
@[no_expose]
noncomputable def bitizedRawLiteralToCanonical :
    Program (ℕ × Bool) (ℕ × Bool)
      bitizedRawLiteralEncoding rawLiteralBitEncoding := by
  let converted := bitizedNaturalToCanonical.parallel
    bitizedBoolToCanonical
  have hword (literal : ℕ × Bool) :
      (rawLiteralStatementWord literal).length ≤
        Polynomial.X.eval
          (bitizedRawLiteralEncoding.encode literal).length := by
    simp [bitizedRawLiteralEncoding, bitizedEncoding_encode,
      encodeAlphabetWord_length]
    omega
  have hfirst : Nonempty
      (Turing.TM2ComputableInPolyTime
        bitizedRawLiteralEncoding.encode
        (prodBitEncoding bitizedNaturalEncoding
          bitizedBoolEncoding).encode
        (id : ℕ × Bool → ℕ × Bool)) := by
    simpa [Function.comp_def] using
      (tm2Polytime_comp_of_output_length
        ⟨AlphabetDecodeMachine.unbitizeInputWitness
          rawLiteralStatementWord
          rawLiteralStatementWord_injective⟩
        ⟨rawLiteralPairUnpackWitness⟩
        Polynomial.X hword)
  have hsecond := converted.polytime
  have hmiddle (literal : ℕ × Bool) :
      ((prodBitEncoding bitizedNaturalEncoding
        bitizedBoolEncoding).encode literal).length ≤
      (Polynomial.C 2 * Polynomial.X + 1).eval
        (bitizedRawLiteralEncoding.encode literal).length := by
    rcases literal with ⟨number, sign⟩
    change (prodBitEncoding bitizedNaturalEncoding
      bitizedBoolEncoding).size (number, sign) ≤
      (Polynomial.C 2 * Polynomial.X + 1).eval
        (bitizedRawLiteralEncoding.size (number, sign))
    simp [prodBitEncoding_size, bitizedRawLiteralEncoding,
      bitizedNaturalEncoding, bitizedBoolEncoding,
      bitizedEncoding_size, rawLiteralStatementWord,
      encodePair_length, Polynomial.eval_add,
      Polynomial.eval_mul]
    omega
  have hmachine : Nonempty
      (Turing.TM2ComputableInPolyTime
        bitizedRawLiteralEncoding.encode
        rawLiteralBitEncoding.encode
        (id : ℕ × Bool → ℕ × Bool)) := by
    have hwitness := tm2Polytime_comp_of_output_length
      hfirst hsecond
        (Polynomial.C 2 * Polynomial.X + 1) hmiddle
    have hconverted : converted.run = id := by
      funext literal
      rcases literal with ⟨number, sign⟩
      rfl
    rw [hconverted] at hwitness
    simpa [Function.comp_def, rawLiteralBitEncoding]
      using hwitness
  exact Program.ofPolytime
    bitizedRawLiteralEncoding rawLiteralBitEncoding id hmachine

@[simp] theorem bitizedRawLiteralToCanonical_run
    (literal : ℕ × Bool) :
    bitizedRawLiteralToCanonical.run literal = literal := by rfl

/-- A bitized public bracketed list can be parsed into opaque element
frames with a standard TM2. The element payloads remain bitized public
words, ready for separate element parsers. -/
private noncomputable def bitizedWrappedListToFramed
    {α : Type} (word : α → List Alphabet)
    (hinj : Function.Injective word)
    (hlistInj : Function.Injective (encodeList word))
    (hwrapped : ∀ value, WrappedBracketWord (word value)) :
    Program (List α) (List α)
      (bitizedEncoding (encodeList word) hlistInj)
      (listBitEncoding (bitizedEncoding word hinj)) := by
  have hbound (values : List α) :
      (encodeList word values).length ≤
        Polynomial.X.eval
          ((bitizedEncoding (encodeList word)
            hlistInj).encode values).length := by
    simp [bitizedEncoding_encode, encodeAlphabetWord_length]
    omega
  have hmachine : Nonempty
      (Turing.TM2ComputableInPolyTime
        (bitizedEncoding (encodeList word) hlistInj).encode
        (listBitEncoding (bitizedEncoding word hinj)).encode
        (id : List α → List α)) := by
    simpa [Function.comp_def] using
      (tm2Polytime_comp_of_output_length
        ⟨AlphabetDecodeMachine.unbitizeInputWitness
          (encodeList word) hlistInj⟩
        (statementWrappedListToFramedPolynomialTime
          word hinj hwrapped)
        Polynomial.X hbound)
  exact Program.ofPolytime _ _ id hmachine

private def rawLiteralPayload (literal : ℕ × Bool) :
    List Alphabet :=
  [.bra] ++ encodeNat literal.1 ++ [.comma] ++
    encodeBool literal.2

private theorem rawLiteral_eq_payload
    (literal : ℕ × Bool) :
    rawLiteralStatementWord literal =
      rawLiteralPayload literal ++ [.ket] := by
  simp [rawLiteralStatementWord, rawLiteralPayload,
    encodePair, List.append_assoc]

private theorem ket_not_mem_rawLiteralPayload
    (literal : ℕ × Bool) :
    .ket ∉ rawLiteralPayload literal := by
  simp [rawLiteralPayload, encodeNat, encodeBool]

/-- The exact public word of one raw clause. -/
def rawClauseStatementWord (clause : List (ℕ × Bool)) :
    List Alphabet :=
  encodeList rawLiteralStatementWord clause

private theorem rawClause_prefix_cancel :
    ∀ (first second : List (ℕ × Bool))
      (tail₁ tail₂ : List Alphabet),
      rawClauseStatementWord first ++ tail₁ =
        rawClauseStatementWord second ++ tail₂ →
      first = second ∧ tail₁ = tail₂ := by
  simpa only [rawClauseStatementWord] using
    (encodeList_prefix_cancel_of_terminal
      rawLiteralStatementWord rawLiteralPayload []
      rawLiteralStatementWord_injective
      rawLiteral_eq_payload
      ket_not_mem_rawLiteralPayload)

theorem rawClauseStatementWord_injective :
    Function.Injective rawClauseStatementWord := by
  intro first second h
  exact (rawClause_prefix_cancel first second [] []
    (by simpa using h)).1

private theorem rawLiteralStatementWord_wrapped
    (literal : ℕ × Bool) :
    WrappedBracketWord (rawLiteralStatementWord literal) := by
  apply wrapped_encodePair encodeNat encodeBool
  · exact bracketWord_encodeNat literal.1
  · simpa [encodeBool] using
      (BracketWord.atom (.bit literal.2)
        (by simp) (by simp))

private theorem rawLiteralStatementWord_bracket
    (literal : ℕ × Bool) :
    BracketWord (rawLiteralStatementWord literal) := by
  simpa [rawLiteralStatementWord] using
    (bracketWord_encodePair encodeNat encodeBool literal
      (bracketWord_encodeNat literal.1)
      (by simpa [encodeBool] using
        (BracketWord.atom (.bit literal.2)
          (by simp) (by simp))))

/-- Parse one bitized public clause word and each signed literal into
canonical framed numeric literal bits. -/
@[no_expose]
noncomputable def bitizedRawClauseToCanonical :
    Program (List (ℕ × Bool)) (List (ℕ × Bool))
      (bitizedEncoding rawClauseStatementWord
        rawClauseStatementWord_injective)
      (listBitEncoding rawLiteralBitEncoding) :=
  ((mapFramedList bitizedRawLiteralToCanonical).comp
    (bitizedWrappedListToFramed rawLiteralStatementWord
      rawLiteralStatementWord_injective
      rawClauseStatementWord_injective
      rawLiteralStatementWord_wrapped)).transport
        id (by intro clause
               change clause.map id = clause
               simp)

@[simp] theorem bitizedRawClauseToCanonical_run
    (clause : List (ℕ × Bool)) :
    bitizedRawClauseToCanonical.run clause = clause := by rfl

/-- Exact public word of a raw numeric clause table. -/
def rawClauseTableStatementWord
    (clauses : List (List (ℕ × Bool))) : List Alphabet :=
  encodeList rawClauseStatementWord clauses

private theorem rawClauseTable_prefix_cancel :
    ∀ (first second : List (List (ℕ × Bool)))
      (tail₁ tail₂ : List Alphabet),
      rawClauseTableStatementWord first ++ tail₁ =
        rawClauseTableStatementWord second ++ tail₂ →
      first = second ∧ tail₁ = tail₂ := by
  simpa only [rawClauseTableStatementWord] using
    (encodeList_prefix_cancel_of_element
      rawClauseStatementWord rawClause_prefix_cancel)

theorem rawClauseTableStatementWord_injective :
    Function.Injective rawClauseTableStatementWord := by
  intro first second h
  exact (rawClauseTable_prefix_cancel first second [] []
    (by simpa using h)).1

private theorem rawClauseStatementWord_wrapped
    (clause : List (ℕ × Bool)) :
    WrappedBracketWord (rawClauseStatementWord clause) := by
  exact wrapped_encodeList rawLiteralStatementWord clause
    (by intro literal _
        exact rawLiteralStatementWord_bracket literal)

/-- Parse the bitized public nested clause-table word into canonical
Boolean frames for all numeric literals. Both levels use the same
finite bracketed-list scanner and the checked element parsers. -/
@[no_expose]
noncomputable def bitizedRawClauseTableToCanonical :
    Program (List (List (ℕ × Bool)))
      (List (List (ℕ × Bool)))
      (bitizedEncoding rawClauseTableStatementWord
        rawClauseTableStatementWord_injective)
      (listBitEncoding (listBitEncoding rawLiteralBitEncoding)) :=
  ((mapFramedList bitizedRawClauseToCanonical).comp
    (bitizedWrappedListToFramed rawClauseStatementWord
      rawClauseStatementWord_injective
      rawClauseTableStatementWord_injective
      rawClauseStatementWord_wrapped)).transport
        id (by intro clauses
               change clauses.map id = clauses
               simp)

@[simp] theorem bitizedRawClauseTableToCanonical_run
    (clauses : List (List (ℕ × Bool))) :
    bitizedRawClauseTableToCanonical.run clauses = clauses := by rfl

/-- The raw official formula word on numeric fields, prior to width
normalization. -/
def rawFormulaFieldsStatementWord
    (fields : ℕ × List (List (ℕ × Bool))) : List Alphabet :=
  encodePair encodeUnaryCount rawClauseTableStatementWord fields

theorem rawFormulaFieldsStatementWord_injective :
    Function.Injective rawFormulaFieldsStatementWord := by
  apply encodePair_injective_of_noComma
    encodeUnaryCount rawClauseTableStatementWord
  · exact encodeUnaryCount_injective
  · exact rawClauseTableStatementWord_injective
  · intro count
    simp [encodeUnaryCount]

noncomputable abbrev bitizedRawFormulaFieldsEncoding :
    BitEncoding (ℕ × List (List (ℕ × Bool))) :=
  bitizedEncoding rawFormulaFieldsStatementWord
    rawFormulaFieldsStatementWord_injective

private noncomputable def rawFormulaFieldsPairUnpackWitness :
    Turing.TM2ComputableInPolyTime
      rawFormulaFieldsStatementWord
      (prodBitEncoding bitizedUnaryCountEncoding
        (bitizedEncoding rawClauseTableStatementWord
          rawClauseTableStatementWord_injective)).encode
      (id : ℕ × List (List (ℕ × Bool)) →
        ℕ × List (List (ℕ × Bool))) := by
  exact PublicPairUnpacker.pairPolytimeWitness
      encodeUnaryCount rawClauseTableStatementWord
      encodeUnaryCount_injective
      rawClauseTableStatementWord_injective
      (by intro count symbol hmem
          simp [encodeUnaryCount] at hmem
          rcases hmem with ⟨_, rfl⟩
          decide)

private noncomputable def bitizedRawFormulaPairUnpacker :
    Program (ℕ × List (List (ℕ × Bool)))
      (ℕ × List (List (ℕ × Bool)))
      bitizedRawFormulaFieldsEncoding
      (prodBitEncoding bitizedUnaryCountEncoding
        (bitizedEncoding rawClauseTableStatementWord
          rawClauseTableStatementWord_injective)) := by
  have hbound (fields : ℕ × List (List (ℕ × Bool))) :
      (rawFormulaFieldsStatementWord fields).length ≤
        Polynomial.X.eval
          (bitizedRawFormulaFieldsEncoding.encode fields).length := by
    simp [bitizedRawFormulaFieldsEncoding,
      bitizedEncoding_encode, encodeAlphabetWord_length]
    omega
  have hmachine : Nonempty
      (Turing.TM2ComputableInPolyTime
        bitizedRawFormulaFieldsEncoding.encode
        (prodBitEncoding bitizedUnaryCountEncoding
          (bitizedEncoding rawClauseTableStatementWord
            rawClauseTableStatementWord_injective)).encode
        (id : ℕ × List (List (ℕ × Bool)) →
          ℕ × List (List (ℕ × Bool)))) := by
    simpa [Function.comp_def] using
      (tm2Polytime_comp_of_output_length
        ⟨AlphabetDecodeMachine.unbitizeInputWitness
          rawFormulaFieldsStatementWord
          rawFormulaFieldsStatementWord_injective⟩
        ⟨rawFormulaFieldsPairUnpackWitness⟩
        Polynomial.X hbound)
  exact Program.ofPolytime _ _ id hmachine

/-- The public formula pair scanner followed by both levels of
literal-table parsing. The unary count remains in its input-paid public
representation, while the clause table becomes canonical framed bits. -/
@[no_expose]
noncomputable def bitizedRawFormulaFieldsToCanonical :
    Program (ℕ × List (List (ℕ × Bool)))
      (ℕ × List (List (ℕ × Bool)))
      bitizedRawFormulaFieldsEncoding
      (prodBitEncoding bitizedUnaryCountEncoding
        (listBitEncoding (listBitEncoding
          rawLiteralBitEncoding))) :=
  ((Program.identity bitizedUnaryCountEncoding).parallel
    bitizedRawClauseTableToCanonical).comp
    bitizedRawFormulaPairUnpacker

@[simp] theorem bitizedRawFormulaFieldsToCanonical_run
    (fields : ℕ × List (List (ℕ × Bool))) :
    bitizedRawFormulaFieldsToCanonical.run fields = fields := by
  rcases fields with ⟨count, clauses⟩
  rfl

/-- Complete normal-branch program on a bitized public formula input:
parse the count/table, pad each row, then serialize the exact public
formula word in three-bit output symbols. -/
noncomputable def bitizedRawFormulaNormalProgram :
    Program (ℕ × List (List (ℕ × Bool))) (List Alphabet)
      bitizedRawFormulaFieldsEncoding alphabetWordBitEncoding :=
  (paddedRawFormulaSerializerProgram.comp
    bitizedRawFormulaFieldsToCanonical).transport
      (fun fields =>
        encodePair encodeUnaryCount
          (encodeList (encodeList rawLiteralStatementWord))
          (fields.1, fields.2.map padRawClause))
      (by
        rintro ⟨count, clauses⟩
        simp only [Program.comp_run, bitizedRawFormulaFieldsToCanonical_run,
          paddedRawFormulaSerializerProgram_run])

@[simp] theorem bitizedRawFormulaNormalProgram_run
    (fields : ℕ × List (List (ℕ × Bool))) :
    bitizedRawFormulaNormalProgram.run fields =
      encodePair encodeUnaryCount
        (encodeList (encodeList rawLiteralStatementWord))
        (fields.1, fields.2.map padRawClause) := rfl

/-- The public Γ′ formula input is transduced to the normal output
branch by a checked standard polynomial-time TM2. The mathematical
function is total even on an input with an empty clause. -/
theorem rawFormulaNormalPublic_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      rawFormulaFieldsStatementWord
      (id : List Alphabet → List Alphabet)
      (fun fields : ℕ × List (List (ℕ × Bool)) =>
        encodePair encodeUnaryCount
          (encodeList (encodeList rawLiteralStatementWord))
          (fields.1, fields.2.map padRawClause))) := by
  obtain ⟨constant, exponent, hsize⟩ :=
    bitizedRawFormulaNormalProgram.outputSize
  let outputBound : Polynomial ℕ :=
    Polynomial.C constant * (Polynomial.X + 1) ^ exponent
  have houtput (fields : ℕ × List (List (ℕ × Bool))) :
      (alphabetWordBitEncoding.encode
        (bitizedRawFormulaNormalProgram.run fields)).length ≤
      outputBound.eval
        (bitizedRawFormulaFieldsEncoding.encode fields).length := by
    simpa [outputBound, BitEncoding.size,
      Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_pow] using hsize fields
  have hdecoded := tm2Polytime_comp_of_output_length
    bitizedRawFormulaNormalProgram.polytime
    ⟨AlphabetDecodeMachine.unbitizeAnyWitness id⟩
    outputBound houtput
  have hrun : bitizedRawFormulaNormalProgram.run =
      (fun fields : ℕ × List (List (ℕ × Bool)) =>
        encodePair encodeUnaryCount
          (encodeList (encodeList rawLiteralStatementWord))
          (fields.1, fields.2.map padRawClause)) :=
    funext bitizedRawFormulaNormalProgram_run
  rw [hrun] at hdecoded
  have hinput (fields : ℕ × List (List (ℕ × Bool))) :
      (bitizedRawFormulaFieldsEncoding.encode fields).length ≤
      (Polynomial.C 3 * Polynomial.X).eval
        (rawFormulaFieldsStatementWord fields).length := by
    simp [bitizedRawFormulaFieldsEncoding,
      bitizedEncoding_encode, encodeAlphabetWord_length]
  have hwhole := tm2Polytime_comp_of_output_length
    ⟨AlphabetMachine.bitizeOutputWitness
      rawFormulaFieldsStatementWord
      rawFormulaFieldsStatementWord_injective⟩
    hdecoded (Polynomial.C 3 * Polynomial.X) hinput
  simpa [Function.comp_def] using hwhole

/-- On formulas with no empty clause, the normal public machine's
mathematical output is the exact semantic normalization word. -/
theorem rawFormulaNormalWord_eq_rawExactCNFWord
    (fields : ℕ × List (List (ℕ × Bool)))
    (hnoEmpty : [] ∉ fields.2) :
    encodePair encodeUnaryCount
        (encodeList (encodeList rawLiteralStatementWord))
        (fields.1, fields.2.map padRawClause) =
      rawExactCNFWord fields.1 fields.2 := by
  rcases fields with ⟨count, clauses⟩
  simpa using paddedRawFormulaSerializerProgram_run_eq_rawExactCNFWord
    count clauses hnoEmpty

end Undec.Core.Holant.Problem.ThreeCNF
