module

public import Undec.Core.Holant.Problem.PlanarPottsNaturalListParser
public import Undec.Core.Holant.Problem.PlanarPottsDartExpansionNumeric
public import Undec.Core.Holant.Bridge.PublicPairUnpacker.Run
public import Undec.Core.Holant.Bridge.ChallengeNaturalListSerializer
public import Undec.Core.Holant.Bridge.ChallengeAlphabetDecodeMachine
public import Undec.Core.Holant.Complexity.Structured.OfPolytime
public import Undec.Core.Holant.Complexity.Structured.FramedListSplitAt
public import Undec.Core.Holant.Complexity.TM2.Composition

/-!
# The public Potts word as two framed numeric tables

The public source word stores the dart count followed by the rotation
and pairing tables concatenated in one bracketed natural list. A finite
pair scanner isolates the two fields; a finite atom parser frames the
natural list; a structured list split uses the supplied count. On a
certified source map, the result is exactly its two numbered tables.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N

/-- Two parsed public fields, each still in the three-bit statement-symbol
representation. -/
noncomputable abbrev publicPottsPairBits :
    BitEncoding (ℕ × List ℕ) :=
  prodBitEncoding bitizedNaturalEncoding
    bitizedNaturalListEncoding

private theorem encodeNat_noComma
    (value : ℕ) (symbol : Alphabet)
    (hmem : symbol ∈ encodeNat value) :
    symbol ≠ .comma := by
  obtain ⟨bit, _, rfl⟩ := List.mem_map.mp hmem
  simp

/-- The public pair scanner yields the bitized count and complete table
word from the exact official Potts source encoding. -/
@[no_expose] noncomputable def publicPottsPairWitness :
    Turing.TM2ComputableInPolyTime
      (encodePair encodeNat (encodeList encodeNat))
      publicPottsPairBits.encode
      (id : ℕ × List ℕ → ℕ × List ℕ) :=
  PublicPairUnpacker.pairPolytimeWitness
    encodeNat (encodeList encodeNat)
    encodeNat_injective encodeNatList_injective
    encodeNat_noComma

/-- The natural atom's three-bit statement-symbol representation is
converted to the canonical binary natural word by two finite machines. -/
noncomputable def bitizedNaturalToCanonical :
    Program ℕ ℕ bitizedNaturalEncoding N := by
  have hbound (value : ℕ) :
      (encodeNat value).length ≤
        Polynomial.X.eval
          (bitizedNaturalEncoding.encode value).length := by
    simp [bitizedNaturalEncoding,
      bitizedEncoding_encode,
      encodeAlphabetWord_length]
    omega
  have hmachine : Nonempty
      (Turing.TM2ComputableInPolyTime
        bitizedNaturalEncoding.encode (N).encode
        (id : ℕ → ℕ)) := by
    simpa [Function.comp_def] using
      (tm2Polytime_comp_of_output_length
        ⟨AlphabetDecodeMachine.unbitizeInputWitness
          encodeNat encodeNat_injective⟩
        ⟨statementToNaturalPolytimeWitness⟩
        Polynomial.X hbound)
  exact Program.ofPolytime
    bitizedNaturalEncoding N id hmachine

/-- The unwrapped public natural list is converted into canonical Boolean
frames by the dedicated parser after decoding its statement symbols. -/
noncomputable def bitizedNaturalListToFramed :
    Program (List ℕ) (List ℕ)
      bitizedNaturalListEncoding NL := by
  have hbound (values : List ℕ) :
      (encodeList encodeNat values).length ≤
        Polynomial.X.eval
          (bitizedNaturalListEncoding.encode values).length := by
    simp [bitizedNaturalListEncoding,
      bitizedEncoding_encode,
      encodeAlphabetWord_length]
    omega
  have hmachine : Nonempty
      (Turing.TM2ComputableInPolyTime
        bitizedNaturalListEncoding.encode (NL).encode
        (id : List ℕ → List ℕ)) := by
    simpa [Function.comp_def] using
      (tm2Polytime_comp_of_output_length
        ⟨AlphabetDecodeMachine.unbitizeInputWitness
          (encodeList encodeNat)
          encodeNatList_injective⟩
        ⟨NaturalListParser.naturalListPolytimeWitness⟩
        Polynomial.X hbound)
  exact Program.ofPolytime
    bitizedNaturalListEncoding NL id hmachine

/-- The two parsed public fields, now both in canonical framed/natural
Boolean encodings. -/
noncomputable def publicPottsPairToFramed :
    Program (ℕ × List ℕ) (ℕ × List ℕ)
      publicPottsPairBits
      (prodBitEncoding N NL) :=
  bitizedNaturalToCanonical.parallel
    bitizedNaturalListToFramed

@[simp] theorem publicPottsPairToFramed_run
    (fields : ℕ × List ℕ) :
    publicPottsPairToFramed.run fields = fields := by
  rcases fields with ⟨count, table⟩
  rfl

/-- Split the physically framed concatenated table at the public dart
count. This is total even when the count disagrees with table length. -/
noncomputable def publicPottsPairToTables :
    Program (ℕ × List ℕ) (List ℕ × List ℕ)
      publicPottsPairBits
      (prodBitEncoding NL NL) :=
  (splitAtFramedList N).comp publicPottsPairToFramed

@[simp] theorem publicPottsPairToTables_run
    (count : ℕ) (values : List ℕ) :
    publicPottsPairToTables.run (count, values) =
      (values.take count, values.drop count) := by
  simp [publicPottsPairToTables]

/-- The pair parser's intermediate Boolean word is linearly bounded by
the public pair word. -/
private theorem publicPottsPairBits_length_le
    (fields : ℕ × List ℕ) :
    (publicPottsPairBits.encode fields).length ≤
      6 * (encodePair encodeNat
        (encodeList encodeNat) fields).length := by
  rcases fields with ⟨count, table⟩
  change (prodBitEncoding
      (bitizedEncoding encodeNat encodeNat_injective)
      (bitizedEncoding (encodeList encodeNat)
        encodeNatList_injective)).size
        (count, table) ≤
      6 * (encodePair encodeNat
        (encodeList encodeNat) (count, table)).length
  rw [prodBitEncoding_size,
    bitizedEncoding_size, bitizedEncoding_size,
    encodePair_length]
  omega

/-- Public pair syntax is parsed, converted to canonical Boolean words,
and split by a concrete composition of standard polynomial-time TM2s. -/
noncomputable def publicPottsPairToTablesWitness :
    Turing.TM2ComputableInPolyTime
      (encodePair encodeNat (encodeList encodeNat))
      (prodBitEncoding NL NL).encode
      publicPottsPairToTables.run := by
  have hmachine := tm2Polytime_comp_of_output_length
    ⟨publicPottsPairWitness⟩
    publicPottsPairToTables.polytime
    (Polynomial.C 6 * Polynomial.X)
    (by
      intro fields
      simpa using publicPottsPairBits_length_le fields)
  simpa [Function.comp_def] using
    Classical.choice hmachine

/-- Erasing a certified source map to its public count and concatenated
numeric tables. -/
def numericPottsPublicFields
    (input : PlanarPottsInput) : ℕ × List ℕ :=
  (input.val.dartCount,
    (numericPottsTables input).1 ++
      (numericPottsTables input).2)

@[simp] theorem encodePlanarPottsInput_eq_fields
    (input : PlanarPottsInput) :
    encodePlanarPottsInput input =
      encodePair encodeNat (encodeList encodeNat)
        (numericPottsPublicFields input) := by
  rfl

@[simp] theorem publicPottsPairToTables_fields
    (input : PlanarPottsInput) :
    publicPottsPairToTables.run
        (numericPottsPublicFields input) =
      numericPottsTables input := by
  simp [numericPottsPublicFields,
    publicPottsPairToTables_run,
    numericPottsTables]

/-- The actual challenge source word is converted to the exact two
rotation/pairing tables consumed by the numeric expansion program. -/
noncomputable def pottsSourceTablesWitness :
    Turing.TM2ComputableInPolyTime
      encodePlanarPottsInput
      (prodBitEncoding NL NL).encode
      numericPottsTables where
  tm := publicPottsPairToTablesWitness.tm
  inputAlphabet :=
    publicPottsPairToTablesWitness.inputAlphabet
  outputAlphabet :=
    publicPottsPairToTablesWitness.outputAlphabet
  time := publicPottsPairToTablesWitness.time
  outputsFun input := by
    simpa using
      publicPottsPairToTablesWitness.outputsFun
        (numericPottsPublicFields input)

end Undec.Core.Holant.Problem.Potts
