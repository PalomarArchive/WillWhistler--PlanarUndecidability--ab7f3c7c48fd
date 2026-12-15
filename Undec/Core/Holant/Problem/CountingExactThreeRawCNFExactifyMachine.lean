module

public import Undec.Core.Holant.Problem.CountingExactThreeRawCNFDeserializer
public import Undec.Core.Holant.Complexity.Structured.FramedListFilter
public import Undec.Core.Holant.Complexity.Structured.FramedListLength
public import Undec.Core.Holant.Complexity.Structured.Conditional

/-!
# Total public exact-three normalization machine

The public input parser, row padding, and public output serializer are
combined with a physical empty-clause test. The test filters empty framed
rows, then checks whether the filtered table has positive length. This
supplies the contradiction branch required by `rawExactCNFWord`.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.ThreeCNF

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

local notation "RawLiteralBits" => rawLiteralBitEncoding
local notation "RawClauseBits" => listBitEncoding RawLiteralBits
local notation "RawTableBits" => listBitEncoding RawClauseBits

/-- Physical zero-length test for a canonically framed clause. -/
noncomputable def emptyRawClauseProgram :
    Program (List (ℕ × Bool)) Bool
      RawClauseBits boolBitEncoding :=
  equal.comp
    ((lengthFramedList RawLiteralBits).fanout
      (constant RawClauseBits natBitEncoding 0))

@[simp] theorem emptyRawClauseProgram_run
    (clause : List (ℕ × Bool)) :
    emptyRawClauseProgram.run clause = decide (clause = []) := by
  simp [emptyRawClauseProgram, List.length_eq_zero_iff]

/-- Filter physically empty rows and test whether a survivor exists. -/
noncomputable def hasEmptyRawClauseProgram :
    Program (List (List (ℕ × Bool))) Bool
      RawTableBits boolBitEncoding := by
  let emptyRows : Program (List (List (ℕ × Bool)))
      (List (List (ℕ × Bool))) RawTableBits RawTableBits :=
    filterFramedList emptyRawClauseProgram
  let survivorCount : Program (List (List (ℕ × Bool))) ℕ
      RawTableBits natBitEncoding :=
    (lengthFramedList RawClauseBits).comp emptyRows
  let positive : Program (List (List (ℕ × Bool))) Bool
      RawTableBits boolBitEncoding :=
    lessThan.comp
      ((constant RawTableBits natBitEncoding 0).fanout
        survivorCount)
  exact positive.transport
    (fun clauses => decide ([] ∈ clauses))
    (by
      intro clauses
      dsimp [positive, survivorCount, emptyRows]
      simp only [filterFramedList_run]
      induction clauses with
      | nil => rfl
      | cons clause clauses ih =>
          by_cases h : clause = []
          · subst clause
            simp
          · simp [h])

@[simp] theorem hasEmptyRawClauseProgram_run
    (clauses : List (List (ℕ × Bool))) :
    hasEmptyRawClauseProgram.run clauses =
      decide ([] ∈ clauses) := rfl

/-- Total exact-three normalization from parsed public fields. The
count remains in its public unary representation; only the clause table
has been converted to canonical framed numeric bits. -/
noncomputable def rawExactCNFFieldsProgram :
    Program (ℕ × List (List (ℕ × Bool))) (List Alphabet)
      (prodBitEncoding bitizedUnaryCountEncoding RawTableBits)
      alphabetWordBitEncoding := by
  let I := prodBitEncoding bitizedUnaryCountEncoding RawTableBits
  let condition : Program (ℕ × List (List (ℕ × Bool))) Bool
      I boolBitEncoding :=
    hasEmptyRawClauseProgram.comp
      (projectSecond bitizedUnaryCountEncoding RawTableBits)
  let normal : Program (ℕ × List (List (ℕ × Bool)))
      (List Alphabet) I alphabetWordBitEncoding :=
    paddedRawFormulaSerializerProgram
  let contradiction : Program (ℕ × List (List (ℕ × Bool)))
      (List Alphabet) I alphabetWordBitEncoding :=
    constant I alphabetWordBitEncoding exactContradiction.encode
  let selected : Program (ℕ × List (List (ℕ × Bool)))
      (List Alphabet) I alphabetWordBitEncoding :=
    (selectByBool alphabetWordBitEncoding).comp
      (condition.fanout
        (contradiction.fanout normal))
  exact selected.transport
    (fun fields => rawExactCNFWord fields.1 fields.2)
    (by
      intro fields
      rcases fields with ⟨count, clauses⟩
      dsimp [selected, condition, normal, contradiction]
      have hword : rawLiteralStatementWord =
          encodePair encodeNat encodeBool := rfl
      by_cases h : [] ∈ clauses
      · simp [rawExactCNFWord, h]
      · simp [rawExactCNFWord, h, hword])

@[simp] theorem rawExactCNFFieldsProgram_run
    (count : ℕ) (clauses : List (List (ℕ × Bool))) :
    rawExactCNFFieldsProgram.run (count, clauses) =
      rawExactCNFWord count clauses := rfl

/-- Complete checked normalization on the bitized official public
formula word. -/
noncomputable def bitizedRawExactCNFProgram :
    Program (ℕ × List (List (ℕ × Bool))) (List Alphabet)
      bitizedRawFormulaFieldsEncoding alphabetWordBitEncoding :=
  (rawExactCNFFieldsProgram.comp
    bitizedRawFormulaFieldsToCanonical).transport
      (fun fields => rawExactCNFWord fields.1 fields.2)
      (by
        rintro ⟨count, clauses⟩
        simp only [Program.comp_run, bitizedRawFormulaFieldsToCanonical_run,
          rawExactCNFFieldsProgram_run])

@[simp] theorem bitizedRawExactCNFProgram_run
    (fields : ℕ × List (List (ℕ × Bool))) :
    bitizedRawExactCNFProgram.run fields =
      rawExactCNFWord fields.1 fields.2 := rfl

/-- Actual standard-TM2 polynomial-time normalization from the full
public Γ′ raw formula word to its exact public normalized word. -/
theorem rawExactCNFWord_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      rawFormulaFieldsStatementWord
      (id : List Alphabet → List Alphabet)
      (fun fields : ℕ × List (List (ℕ × Bool)) =>
        rawExactCNFWord fields.1 fields.2)) := by
  obtain ⟨constant, exponent, hsize⟩ :=
    bitizedRawExactCNFProgram.outputSize
  let outputBound : Polynomial ℕ :=
    Polynomial.C constant * (Polynomial.X + 1) ^ exponent
  have houtput (fields : ℕ × List (List (ℕ × Bool))) :
      (alphabetWordBitEncoding.encode
        (bitizedRawExactCNFProgram.run fields)).length ≤
      outputBound.eval
        (bitizedRawFormulaFieldsEncoding.encode fields).length := by
    simpa [outputBound, BitEncoding.size,
      Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_pow] using hsize fields
  have hdecoded := tm2Polytime_comp_of_output_length
    bitizedRawExactCNFProgram.polytime
    ⟨AlphabetDecodeMachine.unbitizeAnyWitness id⟩
    outputBound houtput
  have hrun : bitizedRawExactCNFProgram.run =
      (fun fields : ℕ × List (List (ℕ × Bool)) =>
        rawExactCNFWord fields.1 fields.2) :=
    funext bitizedRawExactCNFProgram_run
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

/-- Erase dependent `Fin` proofs from a typed formula while retaining
its exact public word. -/
def rawFieldsOfThreeCNF (formula : ThreeCNF) :
    ℕ × List (List (ℕ × Bool)) :=
  (formula.varCount,
    formula.clauses.map (List.map rawLiteral))

theorem rawFormulaFieldsStatementWord_rawFieldsOfThreeCNF
    (formula : ThreeCNF) :
    rawFormulaFieldsStatementWord
      (rawFieldsOfThreeCNF formula) =
      formula.encode := by
  change rawCNFWord formula.varCount
      (formula.clauses.map (List.map rawLiteral)) =
    formula.encode
  exact rawCNFWord_eq_encode formula

theorem rawExactCNFWord_rawFieldsOfThreeCNF
    (formula : ThreeCNF) :
    rawExactCNFWord (rawFieldsOfThreeCNF formula).1
      (rawFieldsOfThreeCNF formula).2 =
      formula.exactify.encode := by
  change rawExactCNFWord formula.varCount
      (formula.clauses.map (List.map rawLiteral)) =
    formula.exactify.encode
  exact rawExactCNFWord_eq_exactify_encode formula

/-- Exact-width normalization itself is a standard two-tape
polynomial-time transduction on the official `ThreeCNF` and
`ExactThreeCNF` Γ′ encodings. -/
noncomputable def exactifyPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      ThreeCNF.encode ExactThreeCNF.encode
      ThreeCNF.exactify := by
  let raw := Classical.choice rawExactCNFWord_polytime
  exact {
    tm := raw.tm
    inputAlphabet := raw.inputAlphabet
    outputAlphabet := raw.outputAlphabet
    time := raw.time
    outputsFun formula := by
      have h := raw.outputsFun (rawFieldsOfThreeCNF formula)
      simpa [rawFormulaFieldsStatementWord_rawFieldsOfThreeCNF,
        rawExactCNFWord_rawFieldsOfThreeCNF]
        using h }

theorem exactify_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      ThreeCNF.encode ExactThreeCNF.encode
      ThreeCNF.exactify) :=
  ⟨exactifyPolytimeWitness⟩

end Undec.Core.Holant.Problem.ThreeCNF
