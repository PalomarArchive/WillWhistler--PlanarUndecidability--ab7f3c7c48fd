module

public import Undec.Core.Holant.Problem.CountingCircuitRowsDeserializer
public import Undec.Core.Holant.Problem.CountingUnaryCountTranscoder
public import Undec.Core.Holant.Bridge.PublicPairUnpacker.Run
public import Undec.Core.Holant.Bridge.ChallengeAlphabetDecodeMachine
public import Undec.Core.Holant.Complexity.Structured.OfPolytime
public import Undec.Core.Holant.Complexity.TM2.Composition

/-!
# Physical parser for the canonical public circuit fields

The public circuit code is three nested bracketed pairs, followed by
the nested gate-row table. We unpack those pairs with the standard
finite scanner, retain the two width words in their source-paid unary
representation, and parse the output index and gate rows to canonical
binary numeric frames.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.CircuitFieldsDeserializer

open scoped Classical
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

/-- Generic checked bitized-public-pair to bitized-field adapter. -/
noncomputable def bitizedPairToProduct
    {A B : Type}
    (encodeA : A → List Alphabet)
    (encodeB : B → List Alphabet)
    (hinjA : Function.Injective encodeA)
    (hinjB : Function.Injective encodeB)
    (hcomma : ∀ a, .comma ∉ encodeA a) :
    Program (A × B) (A × B)
      (bitizedEncoding (encodePair encodeA encodeB)
        (encodePair_injective_of_noComma
          encodeA encodeB hinjA hinjB hcomma))
      (prodBitEncoding
        (bitizedEncoding encodeA hinjA)
        (bitizedEncoding encodeB hinjB)) := by
  let pairWord := encodePair encodeA encodeB
  let pairInj := encodePair_injective_of_noComma
    encodeA encodeB hinjA hinjB hcomma
  let inputBits := bitizedEncoding pairWord pairInj
  let outputBits := prodBitEncoding
    (bitizedEncoding encodeA hinjA)
    (bitizedEncoding encodeB hinjB)
  have hbound (fields : A × B) :
      (pairWord fields).length ≤
        Polynomial.X.eval (inputBits.encode fields).length := by
    simp [inputBits, pairWord, bitizedEncoding_encode,
      encodeAlphabetWord_length]
    omega
  have hmachine : Nonempty
      (Turing.TM2ComputableInPolyTime
        inputBits.encode outputBits.encode
        (id : A × B → A × B)) := by
    simpa [inputBits, outputBits, pairWord,
      Function.comp_def] using
      (tm2Polytime_comp_of_output_length
        ⟨AlphabetDecodeMachine.unbitizeInputWitness
          pairWord pairInj⟩
        ⟨PublicPairUnpacker.pairPolytimeWitness
          encodeA encodeB hinjA hinjB
          (by
            intro a symbol hmem heq
            subst symbol
            exact hcomma a hmem)⟩
        Polynomial.X hbound)
  exact Program.ofPolytime inputBits outputBits id hmachine

@[simp] theorem bitizedPairToProduct_run
    {A B : Type}
    (encodeA : A → List Alphabet)
    (encodeB : B → List Alphabet)
    (hinjA : Function.Injective encodeA)
    (hinjB : Function.Injective encodeB)
    (hcomma : ∀ a, .comma ∉ encodeA a)
    (fields : A × B) :
    (bitizedPairToProduct encodeA encodeB
      hinjA hinjB hcomma).run fields = fields := rfl

local notation "Rows" => List (List ℕ)
local notation "OutputRows" => ℕ × Rows
local notation "GateFields" => ℕ × OutputRows
local notation "CircuitFields" => ℕ × GateFields

local notation "rowsWord" =>
  encodeList (encodeList encodeNat)

local notation "outputRowsWord" =>
  encodePair encodeNat rowsWord

local notation "gateFieldsWord" =>
  encodePair ThreeCNF.encodeUnaryCount outputRowsWord

/-- The exact official numeric circuit-field word, before attaching
dependent gate-validity proofs. -/
def circuitFieldsWord : CircuitFields → List Alphabet :=
  encodePair ThreeCNF.encodeUnaryCount gateFieldsWord

@[simp] theorem circuitFieldsWord_typed
    {inputs gates : ℕ}
    (circuit : SequentialBooleanCircuit inputs gates) :
    circuitFieldsWord
      (inputs, (gates,
        (circuit.output.val, circuit.rawGateRows))) =
      circuit.encode := rfl

private theorem outputRowsWord_injective :
    Function.Injective outputRowsWord := by
  exact encodePair_injective_of_noComma
    encodeNat rowsWord
    encodeNat_injective
    SequentialBooleanCircuit.encodeRawGateRows_injective
    (by intro n; simp [encodeNat])

private theorem gateFieldsWord_injective :
    Function.Injective gateFieldsWord := by
  exact encodePair_injective_of_noComma
    ThreeCNF.encodeUnaryCount outputRowsWord
    ThreeCNF.encodeUnaryCount_injective
    outputRowsWord_injective
    (by intro n; simp [ThreeCNF.encodeUnaryCount])

/-- Public circuit-field words are injective as numeric tuples. -/
theorem circuitFieldsWord_injective :
    Function.Injective circuitFieldsWord := by
  exact encodePair_injective_of_noComma
    ThreeCNF.encodeUnaryCount gateFieldsWord
    ThreeCNF.encodeUnaryCount_injective
    gateFieldsWord_injective
    (by intro n; simp [ThreeCNF.encodeUnaryCount])

private noncomputable abbrev OutputRowsBitized :=
  bitizedEncoding outputRowsWord outputRowsWord_injective
private noncomputable abbrev GateFieldsBitized :=
  bitizedEncoding gateFieldsWord gateFieldsWord_injective
noncomputable abbrev CircuitFieldsBitized :=
  bitizedEncoding circuitFieldsWord circuitFieldsWord_injective

private noncomputable def parseOutputRows :
    Program OutputRows OutputRows
      OutputRowsBitized
      (prodBitEncoding natBitEncoding
        (listBitEncoding (listBitEncoding natBitEncoding))) :=
  (Potts.bitizedNaturalToCanonical.parallel
    CircuitRowsDeserializer.toCanonical).comp
      (bitizedPairToProduct encodeNat rowsWord
        encodeNat_injective
        SequentialBooleanCircuit.encodeRawGateRows_injective
        (by intro n; simp [encodeNat]))

private noncomputable def parseGateFields :
    Program GateFields GateFields
      GateFieldsBitized
      (prodBitEncoding ThreeCNF.bitizedUnaryCountEncoding
        (prodBitEncoding natBitEncoding
          (listBitEncoding (listBitEncoding natBitEncoding)))) :=
  ((Program.identity ThreeCNF.bitizedUnaryCountEncoding).parallel
    parseOutputRows).comp
      (bitizedPairToProduct
        ThreeCNF.encodeUnaryCount outputRowsWord
        ThreeCNF.encodeUnaryCount_injective
        outputRowsWord_injective
        (by intro n; simp [ThreeCNF.encodeUnaryCount]))

/-- Complete checked parser. Both source widths retain their bitized
public unary words; the output gate and rows become binary frames. -/
@[no_expose]
noncomputable def parse :
    Program CircuitFields CircuitFields
      CircuitFieldsBitized
      (prodBitEncoding ThreeCNF.bitizedUnaryCountEncoding
        (prodBitEncoding ThreeCNF.bitizedUnaryCountEncoding
          (prodBitEncoding natBitEncoding
            (listBitEncoding (listBitEncoding natBitEncoding))))) :=
  ((Program.identity ThreeCNF.bitizedUnaryCountEncoding).parallel
    parseGateFields).comp
      (bitizedPairToProduct
        ThreeCNF.encodeUnaryCount gateFieldsWord
        ThreeCNF.encodeUnaryCount_injective
        gateFieldsWord_injective
        (by intro n; simp [ThreeCNF.encodeUnaryCount]))

@[simp] theorem parse_run (fields : CircuitFields) :
    parse.run fields = fields := by
  rcases fields with ⟨inputs, gates, output, rows⟩
  rfl

end Undec.Core.Holant.Problem.CircuitFieldsDeserializer
