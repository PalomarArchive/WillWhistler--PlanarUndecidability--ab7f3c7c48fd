module

public import Undec.Core.Holant.Problem.PlanarPottsSeriesAllFieldsProgram
public import Undec.Core.Holant.Problem.PlanarPottsPublicWordSerializer
public import Undec.Core.Holant.Problem.PlanarPottsRepresentativeCount
public import Mathlib.Tactic

/-!
# Public standard-TM2 word writer for all-edge Potts series subdivision

The source parser, capped numeric table fold, field join and official
serializer are composed here. The public word length and the source
parser's intermediate framed size are both bounded explicitly.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Rows" => prodBitEncoding NL NL
local notation "B" => alphabetWordBitEncoding

/-- The numeric all-edge writer followed by the official public-word
serializer, as one standard-TM2 structured program. -/
noncomputable def seriesAllWordProgram :
    Program (List ℕ × List ℕ) (List Alphabet) Rows B :=
  publicFieldsWord.comp seriesAllFieldsProgram

/-- Exact output word on every certified public plane map. -/
theorem seriesAllWordProgram_correct
    (input : PlanarPottsInput) :
    seriesAllWordProgram.run (numericPottsTables input) =
      encodePlanarPottsInput
        (seriesSubdivideAllPlanarPottsInput input
          (input.val.dartCount + 1)) := by
  change publicFieldsWord.run
    (seriesAllFieldsProgram.run (numericPottsTables input)) = _
  rw [seriesAllFieldsProgram_correct]
  exact publicFieldsWord_input _

/-- The source public word pays for its framed numeric tables. -/
theorem seriesSourceRows_size_le_publicWord
    (input : PlanarPottsInput) :
    (Rows).size (numericPottsTables input) ≤
      20 * ((encodePlanarPottsInput input).length + 1) ^ 2 := by
  let n := input.val.dartCount
  let L := (encodePlanarPottsInput input).length
  have hsize := numericPottsTables_framedSize_le input
  have hn : n ≤ L :=
    dartCount_le_encodePlanarPottsInput_length input
  have hmul : n * (n + 1) ≤ L * (L + 1) :=
    Nat.mul_le_mul hn (by omega)
  nlinarith

/-- The complete series output has at most a quadratic number of
darts in the source word length. -/
theorem seriesAll_dartCount_le_publicWord_sq
    (input : PlanarPottsInput) :
    (seriesSubdivideAllPlanarPottsInput input
      (input.val.dartCount + 1)).val.dartCount + 1 ≤
        2 * ((encodePlanarPottsInput input).length + 1) ^ 2 := by
  let n := input.val.dartCount
  let L := (encodePlanarPottsInput input).length
  have hcount := seriesSubdivideAll_dartCount input (n + 1)
  have hrep :=
    planarPottsEdgeRepresentatives_two_mul_card_eq_dartCount
      input.val input.property.1
  have hn : n ≤ L :=
    dartCount_le_encodePlanarPottsInput_length input
  have hmul : n * (n + 1) ≤ L * (L + 1) :=
    Nat.mul_le_mul hn (by omega)
  nlinarith

/-- The official serialized output remains polynomial in the official
source word, including all binary indices and punctuation. -/
theorem seriesAll_publicWord_length_le
    (input : PlanarPottsInput) :
    (encodePlanarPottsInput
      (seriesSubdivideAllPlanarPottsInput input
        (input.val.dartCount + 1))).length ≤
      8 * ((encodePlanarPottsInput input).length + 1) ^ 4 + 4 := by
  let M := (seriesSubdivideAllPlanarPottsInput input
    (input.val.dartCount + 1)).val.dartCount + 1
  let L := (encodePlanarPottsInput input).length
  have hword := encodePlanarPottsInput_length_le_dartCount
    (seriesSubdivideAllPlanarPottsInput input
      (input.val.dartCount + 1))
  have hsize := seriesAll_dartCount_le_publicWord_sq input
  have hmul : M * M ≤
      (2 * (L + 1) ^ 2) * (2 * (L + 1) ^ 2) :=
    Nat.mul_le_mul hsize hsize
  nlinarith

/-- A standard-TM2 machine computes the official public series output
word from the official public source word. -/
theorem seriesAllWord_public_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      encodePlanarPottsInput (id : List Alphabet → List Alphabet)
      (fun input : PlanarPottsInput =>
        encodePlanarPottsInput
          (seriesSubdivideAllPlanarPottsInput input
            (input.val.dartCount + 1)))) := by
  obtain ⟨constant, exponent, hbound⟩ :=
    seriesAllWordProgram.outputSize
  let wordBound : Polynomial ℕ :=
    Polynomial.C constant * (Polynomial.X + 1) ^ exponent
  have hword (rows : List ℕ × List ℕ) :
      ((B).encode (seriesAllWordProgram.run rows)).length ≤
        wordBound.eval ((Rows).encode rows).length := by
    simpa [wordBound, BitEncoding.size,
      Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_pow] using hbound rows
  have hphysical := tm2Polytime_comp_of_output_length
    seriesAllWordProgram.polytime
    ⟨AlphabetDecodeMachine.unbitizeAnyWitness id⟩
    wordBound hword
  let rowsBound : Polynomial ℕ :=
    Polynomial.C 20 * (Polynomial.X + 1) ^ 2
  have hrows (input : PlanarPottsInput) :
      ((Rows).encode (numericPottsTables input)).length ≤
        rowsBound.eval (encodePlanarPottsInput input).length := by
    simpa [rowsBound, BitEncoding.size,
      Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_pow] using
        seriesSourceRows_size_le_publicWord input
  have hcomposed := tm2Polytime_comp_of_output_length
    ⟨pottsSourceTablesWitness⟩ hphysical rowsBound hrows
  simpa [Function.comp_def, seriesAllWordProgram_correct] using
    hcomposed

end Undec.Core.Holant.Problem.Potts
