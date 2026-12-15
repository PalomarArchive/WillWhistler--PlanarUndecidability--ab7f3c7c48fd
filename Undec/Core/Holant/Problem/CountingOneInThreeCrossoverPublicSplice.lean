module

public import Undec.Core.Holant.Problem.CountingOneInThreePublicClauseParser
public import Undec.Core.Holant.Problem.CountingOneInThreeCrossoverSpliceWordProgram

/-!
# Public-input crossover splice with supplied occurrence sites

The first stage parses the exact positive-one-in-three public formula
word into its unary width and framed numeric clauses. Two supplied
binary occurrence sites are then routed to the checked physical splice
writer. On typed in-range sites, the output is exactly the official
word of the parsimonious formula splice. This is an exact reduction
component, with the geometric crossing-site selection still separate.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.OneInThreeCrossoverPublicSplice

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open OneInThreePublicEncoding
open OneInThreeSpliceRaw

local notation "N" => natBitEncoding
local notation "U" => ThreeCNF.bitizedUnaryCountEncoding
local notation "Site" => prodBitEncoding N N
local notation "Sites" => prodBitEncoding Site Site
local notation "Triple" => prodBitEncoding N Site
local notation "Rows" => listBitEncoding Triple
local notation "Parsed" => prodBitEncoding U Rows
local notation "Input" => prodBitEncoding Sites bitizedFields
local notation "Source" => prodBitEncoding U (prodBitEncoding Sites Rows)
local notation "B" => alphabetWordBitEncoding

/-- The outer public pair scanner separates the unary count from the
nested clause table; the latter is parsed into canonical triple frames. -/
noncomputable def formulaFields :
    Program (ℕ × List (ℕ × ℕ × ℕ))
      (ℕ × List (ℕ × ℕ × ℕ)) bitizedFields Parsed :=
  ((Program.identity U).parallel
    OneInThreePublicClauseParser.clauses).comp
      (OneInThreePublicPairParser.pairFields
        ThreeCNF.encodeUnaryCount clauseTableWord
        ThreeCNF.encodeUnaryCount_injective
        clauseTableWord_injective
        (by intro count
            simp [ThreeCNF.encodeUnaryCount]))

@[simp] theorem formulaFields_run
    (n : ℕ) (clauses : List (ℕ × ℕ × ℕ)) :
    formulaFields.run (n, clauses) = (n, clauses) := by
  change (n, OneInThreePublicClauseParser.clauses.run clauses) =
    (n, clauses)
  rw [OneInThreePublicClauseParser.clauses_run]

/-- Parse the public formula while retaining both supplied site pairs,
then route the fields into the structured-input splice writer. -/
noncomputable def source :
    Program (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (ℕ × List (ℕ × ℕ × ℕ)))
      (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
        List (ℕ × ℕ × ℕ))) Input Source := by
  let parsed := (Program.identity Sites).parallel formulaFields
  let parseOutput := prodBitEncoding Sites Parsed
  let sites := projectFirst Sites Parsed
  let fields := projectSecond Sites Parsed
  let width := (projectFirst U Rows).comp fields
  let clauses := (projectSecond U Rows).comp fields
  exact (width.fanout (sites.fanout clauses)).comp parsed

@[simp] theorem source_run
    (first second : ℕ × ℕ) (n : ℕ)
    (clauses : List (ℕ × ℕ × ℕ)) :
    source.run ((first, second), (n, clauses)) =
      (n, ((first, second), clauses)) := by
  simp [source, formulaFields_run]

/-- Complete public-input standard-TM2 crossover-splice writer with
two explicitly supplied binary occurrence sites. -/
noncomputable def word :
    Program (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (ℕ × List (ℕ × ℕ × ℕ)))
      (List Alphabet) Input B :=
  OneInThreeCrossoverSpliceWordProgram.word.comp source

@[simp] theorem word_run
    (first second : ℕ × ℕ) (n : ℕ)
    (clauses : List (ℕ × ℕ × ℕ)) :
    word.run ((first, second), (n, clauses)) =
      OneInThreeCrossoverSpliceWordProgram.word.run
        (n, ((first, second), clauses)) := by
  simp [word]

/-- The parser/writer computes exactly the typed parsimonious splice,
starting with the formula's official public encoding and valid sites. -/
theorem word_typed
    (formula : PositiveOneInThreeCNF)
    (first second : formula.OccurrenceSite) :
    word.run
      ((rawSite first, rawSite second),
        (formula.varCount,
          formula.clauses.map OneInThreeWordProgram.rawClause)) =
      (formula.spliceCrossover first second).encode := by
  rw [word_run]
  exact OneInThreeCrossoverSpliceWordProgram.word_typed
    formula first second

/-- The first field of the input is the two binary sites. The second
field is precisely the formula's public word, encoded as fixed
three-bit statement symbols. -/
theorem input_typed_encode
    (formula : PositiveOneInThreeCNF)
    (first second : formula.OccurrenceSite) :
    (Input).encode
      ((rawSite first, rawSite second),
        (formula.varCount,
          formula.clauses.map OneInThreeWordProgram.rawClause)) =
      (prodBitEncoding Sites B).encode
        ((rawSite first, rawSite second), formula.encode) := by
  have hword := OneInThreeWordProgram.word_typed formula
  have hfields : fieldsWord
      (formula.varCount,
        formula.clauses.map OneInThreeWordProgram.rawClause) =
        formula.encode := by
    exact hword
  change (prodBitEncoding Sites B).encode
      ((rawSite first, rawSite second),
        fieldsWord (formula.varCount,
          formula.clauses.map OneInThreeWordProgram.rawClause)) =
    (prodBitEncoding Sites B).encode
      ((rawSite first, rawSite second), formula.encode)
  rw [hfields]

/-- The physical writer is polynomial-time on the complete bitized
public source word and the two separately framed binary sites. -/
theorem word_public_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      (Input).encode (id : List Alphabet → List Alphabet)
      word.run) := by
  obtain ⟨constant, exponent, hbound⟩ := word.outputSize
  let bound : Polynomial ℕ :=
    Polynomial.C constant * (Polynomial.X + 1) ^ exponent
  have hmiddle (fields : ((ℕ × ℕ) × (ℕ × ℕ)) ×
      (ℕ × List (ℕ × ℕ × ℕ))) :
      ((B).encode (word.run fields)).length ≤
        bound.eval ((Input).encode fields).length := by
    simpa [bound, BitEncoding.size,
      Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_pow] using hbound fields
  have hwitness := tm2Polytime_comp_of_output_length
    word.polytime
    ⟨AlphabetDecodeMachine.unbitizeAnyWitness id⟩
    bound hmiddle
  simpa [Function.comp_def] using hwitness

end Undec.Core.Holant.Problem.OneInThreeCrossoverPublicSplice
