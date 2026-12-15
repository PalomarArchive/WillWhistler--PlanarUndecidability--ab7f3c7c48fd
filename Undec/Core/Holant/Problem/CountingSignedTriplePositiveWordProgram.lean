module

public import Undec.Core.Holant.Problem.CountingSignedTriplePositiveRowsProgram
public import Undec.Core.Holant.Problem.CountingExactThreeRawCNFDeserializer

/-!
# Official source-word to positive one-in-three word

The program parses the genuine exact-width signed-three-CNF public word,
selects its ordered signed occurrences, writes the positive clause table,
and serializes the exact official one-in-three word. The input parser is
total on arbitrary raw numeric rows; equality with the typed target is
proved for the public exact-width source class.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.SignedTriplePositiveWordProgram

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open SignedTriplePositiveNumeric

private abbrev N := natBitEncoding
private noncomputable abbrev U := ThreeCNF.bitizedUnaryCountEncoding
private abbrev L := prodBitEncoding N boolBitEncoding
private abbrev R := listBitEncoding L
private abbrev RS := listBitEncoding R
private abbrev T := prodBitEncoding L (prodBitEncoding L L)
private abbrev TS := listBitEncoding T
private abbrev C := prodBitEncoding N (prodBitEncoding N N)
private abbrev CS := listBitEncoding C
private noncomputable abbrev RawFields := prodBitEncoding U RS
private noncomputable abbrev TripleFields := prodBitEncoding U TS
private noncomputable abbrev TargetFields := prodBitEncoding U CS

private noncomputable def tripleFields :
    Program (ℕ × List (List RawLiteral))
      (ℕ × List RawTriple) RawFields TripleFields :=
  (Program.identity U).parallel
    SignedTripleRawRowProgram.rows

private noncomputable def targetFields :
    Program (ℕ × List RawTriple)
      (ℕ × List RawClause) TripleFields TargetFields :=
  SignedTriplePositiveRowsProgram.positiveCountPublic.fanout
    SignedTriplePositiveRowsProgram.positiveClauses

/-- A checked structured program whose result is a *word*, including
the literal official brackets, commas, and unary target variable count. -/
@[no_expose] noncomputable def word :
    Program (ℕ × List (List RawLiteral))
      (List Alphabet)
      ThreeCNF.bitizedRawFormulaFieldsEncoding
      alphabetWordBitEncoding :=
  OneInThreeWordProgram.word.comp
    (targetFields.comp
      (tripleFields.comp
        ThreeCNF.bitizedRawFormulaFieldsToCanonical))

@[simp] theorem word_run (fields : ℕ × List (List RawLiteral)) :
    word.run fields =
      OneInThreeWordProgram.word.run
        (positiveVarCount fields.1
            (fields.2.map SignedTripleRawRowProgram.rawTriple).length,
          SignedTriplePositiveNumeric.positiveClauses fields.1
            (fields.2.map SignedTripleRawRowProgram.rawTriple)) := by
  rcases fields with ⟨varCount, clauses⟩
  change OneInThreeWordProgram.word.run
      (targetFields.run
        (tripleFields.run
          (ThreeCNF.bitizedRawFormulaFieldsToCanonical.run
            (varCount, clauses)))) = _
  rw [ThreeCNF.bitizedRawFormulaFieldsToCanonical_run]
  simp [targetFields, tripleFields]

/-- On every exact-width typed source, the writer emits the target's
exact official positive one-in-three word. -/
theorem word_typed (formula : ThreeCNF.ExactThreeCNF) :
    word.run
      (formula.formula.varCount,
        formula.formula.clauses.map
          (List.map ThreeCNF.rawLiteral)) =
      formula.signedTripleView.positiveFormula.encode := by
  rw [word_run]
  have hrows := SignedTripleRawRowProgram.rows_typed formula
  simp only [SignedTripleRawRowProgram.rows_run] at hrows
  rw [hrows]
  have htable :=
    SignedTriplePositiveNumeric.positiveClauses_typed
      formula.signedTripleView
  have htable' :
      SignedTriplePositiveNumeric.positiveClauses
          formula.formula.varCount
          (formula.signedTripleView.clauses.map eraseTriple) =
        formula.signedTripleView.positiveFormula.clauses.map
          OneInThreeWordProgram.rawClause := by
    simpa [ThreeCNF.ExactThreeCNF.signedTripleView] using htable
  rw [htable']
  simpa [SignedTriplePositiveNumeric.positiveVarCount,
    SignedTripleCNF.positiveVarCount,
    SignedTripleCNF.positiveFormula,
    ThreeCNF.ExactThreeCNF.signedTripleView] using
    OneInThreeWordProgram.word_typed
      formula.signedTripleView.positiveFormula

/-- The official numeric signed source word has a standard polynomial
time TM2 writer to the literal official target word. -/
theorem word_public_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      ThreeCNF.rawFormulaFieldsStatementWord
      (id : List Alphabet → List Alphabet)
      word.run) := by
  obtain ⟨constant, exponent, hsize⟩ := word.outputSize
  let bound : Polynomial ℕ :=
    Polynomial.C constant * (Polynomial.X + 1) ^ exponent
  have houtput (fields : ℕ × List (List RawLiteral)) :
      (alphabetWordBitEncoding.encode (word.run fields)).length ≤
        bound.eval
          (ThreeCNF.bitizedRawFormulaFieldsEncoding.encode fields).length := by
    simpa [bound, BitEncoding.size,
      Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_pow] using hsize fields
  have hdecoded := tm2Polytime_comp_of_output_length
    word.polytime
    ⟨AlphabetDecodeMachine.unbitizeAnyWitness id⟩
    bound houtput
  have hinput (fields : ℕ × List (List RawLiteral)) :
      (ThreeCNF.bitizedRawFormulaFieldsEncoding.encode fields).length ≤
      (Polynomial.C 3 * Polynomial.X).eval
        (ThreeCNF.rawFormulaFieldsStatementWord fields).length := by
    simp [ThreeCNF.bitizedRawFormulaFieldsEncoding,
      bitizedEncoding_encode, encodeAlphabetWord_length]
  have hwhole := tm2Polytime_comp_of_output_length
    ⟨AlphabetMachine.bitizeOutputWitness
      ThreeCNF.rawFormulaFieldsStatementWord
      ThreeCNF.rawFormulaFieldsStatementWord_injective⟩
    hdecoded (Polynomial.C 3 * Polynomial.X) hinput
  simpa [Function.comp_def] using hwhole

/-- Erasing finite-bound proofs from the public exact-width source
preserves its complete official word. -/
theorem source_word_typed (formula : ThreeCNF.ExactThreeCNF) :
    ThreeCNF.rawFormulaFieldsStatementWord
      (formula.formula.varCount,
        formula.formula.clauses.map
          (List.map ThreeCNF.rawLiteral)) =
      formula.encode := by
  change ThreeCNF.rawCNFWord formula.formula.varCount
      (formula.formula.clauses.map
        (List.map ThreeCNF.rawLiteral)) =
        formula.formula.encode
  exact ThreeCNF.rawCNFWord_eq_encode formula.formula

/-- The same standard TM2 machine, now stated directly on the official
typed source and target encodings. No promise about arbitrary malformed
Γ′ words is needed for this exact-width source class. -/
noncomputable def exactWidthPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      ThreeCNF.ExactThreeCNF.encode
      PositiveOneInThreeCNF.encode
      (fun formula : ThreeCNF.ExactThreeCNF =>
        formula.signedTripleView.positiveFormula) := by
  let raw := Classical.choice word_public_polytime
  exact {
    tm := raw.tm
    inputAlphabet := raw.inputAlphabet
    outputAlphabet := raw.outputAlphabet
    time := raw.time
    outputsFun formula := by
      have h := raw.outputsFun
        (formula.formula.varCount,
          formula.formula.clauses.map
            (List.map ThreeCNF.rawLiteral))
      simpa only [source_word_typed, word_typed, id_eq] using h }

theorem exact_width_signed_to_positive_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      ThreeCNF.ExactThreeCNF.encode
      PositiveOneInThreeCNF.encode
      (fun formula : ThreeCNF.ExactThreeCNF =>
        formula.signedTripleView.positiveFormula)) :=
  ⟨exactWidthPolytimeWitness⟩

end Undec.Core.Holant.Problem.SignedTriplePositiveWordProgram
