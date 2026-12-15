module

public import Undec.Core.Holant.Bridge.ChallengeRowSerializer
public import Undec.Core.Holant.Bridge.ChallengeRawCodeTripleMachine.Run
public import Undec.Core.Holant.Complexity.EncodingTransport

/-!
# Serialization to the exact official raw-code word

The finite field assembler consumes the bitized edge count and ordered row
lists. The component serializers and exact erasure equality extend this to
every dependent statement `RawCode`, including malformed codes. No input
validity or planarity assumption is used by the machine.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

/-- The bitized natural and two complete row-list words. -/
noncomputable abbrev serializedRawFieldsEncoding :
    BitEncoding (ℕ × (List Alphabet × List Alphabet)) :=
  prodBitEncoding bitizedNaturalEncoding
    (prodBitEncoding alphabetWordBitEncoding alphabetWordBitEncoding)

/-- A three-field assembler instantiated with the official count word. -/
def numericRawCodeStatementWord (code : NumericCode) :
    List Alphabet :=
  RawCodeTripleMachine.tripleWord
    (encodeNat code.1,
      (encodeList numericRowStatementWord code.2.1,
        encodeList numericRowStatementWord code.2.2))

/-- The finite assembler computes the exact numeric-code word. -/
noncomputable def numericRawCodeTripleWitness :
    Turing.TM2ComputableInPolyTime
      serializedRawFieldsEncoding.encode
      alphabetWordBitEncoding.encode
      (fun fields : ℕ × (List Alphabet × List Alphabet) =>
        RawCodeTripleMachine.tripleWord
          (encodeNat fields.1, fields.2)) where
  tm := RawCodeTripleMachine.tripleWitness.tm
  inputAlphabet := RawCodeTripleMachine.tripleWitness.inputAlphabet
  outputAlphabet := RawCodeTripleMachine.tripleWitness.outputAlphabet
  time := RawCodeTripleMachine.tripleWitness.time
  outputsFun fields := by
    have h := RawCodeTripleMachine.tripleWitness.outputsFun
      (encodeNat fields.1, fields.2)
    simpa [serializedRawFieldsEncoding,
      bitizedNaturalEncoding, bitizedEncoding_encode,
      alphabetWordBitEncoding, prodBitEncoding_encode]
      using h

/-- The assembler adds only the four outer punctuation symbols. -/
theorem numericRawCodeTriple_outputSize :
    PolynomialOutputSize serializedRawFieldsEncoding
      alphabetWordBitEncoding
      (fun fields : ℕ × (List Alphabet × List Alphabet) =>
        RawCodeTripleMachine.tripleWord
          (encodeNat fields.1, fields.2)) := by
  refine ⟨15, 1, ?_⟩
  intro fields
  rcases fields with ⟨count, left, right⟩
  simp only [serializedRawFieldsEncoding,
    alphabetWordBitEncoding_size, prodBitEncoding_size,
    bitizedNaturalEncoding, bitizedEncoding_size, pow_one]
  simp [RawCodeTripleMachine.tripleWord]
  omega

noncomputable def numericRawCodeTripleProgram :
    Program (ℕ × (List Alphabet × List Alphabet)) (List Alphabet)
      serializedRawFieldsEncoding alphabetWordBitEncoding where
  run fields := RawCodeTripleMachine.tripleWord
    (encodeNat fields.1, fields.2)
  outputSize := numericRawCodeTriple_outputSize
  polytime := ⟨numericRawCodeTripleWitness⟩

/-- Full finite-machine serialization of the proof-free numeric code. -/
noncomputable def numericRawCodeSerializerProgram :
    Program NumericCode (List Alphabet)
      numericCodeBitEncoding alphabetWordBitEncoding :=
  (numericRawCodeTripleProgram.comp
    (naturalToBitizedProgram.parallel
      (numericRowListSerializerProgram.parallel
        numericRowListSerializerProgram))).transport
    numericRawCodeStatementWord
    (fun code => by
      rcases code with ⟨count, left, right⟩
      simp [numericRawCodeStatementWord,
        numericRawCodeTripleProgram,
        naturalToBitizedProgram,
        numericRowListSerializerProgram,
        statementWordListSerializerProgram,
        numericRowSerializerProgram,
        naturalListSerializerProgram])

/-- Proof erasure preserves every symbol of the official raw-code word. -/
theorem numericRawCodeStatementWord_toNumeric
    (code : RawCode) :
    numericRawCodeStatementWord code.toNumeric =
      encodeRawCode code := by
  simp [numericRawCodeStatementWord,
    RawCodeTripleMachine.tripleWord, RawCode.toNumeric,
    numericRowListStatementWord_toNumeric,
    encodeRawCode]

/-- A standard polynomial-time TM2 converts the reusable Boolean raw code
to its exact three-bit official statement representation. -/
theorem rawCode_official_serializer_polytime :
    PolytimeComputable rawCodeBitEncoding
      (bitizedEncoding encodeRawCode encodeRawCode_injective)
      (id : RawCode → RawCode) := by
  exact PolytimeComputable.transport_encoding
    (rawInputEncoding := numericCodeBitEncoding)
    (rawOutputEncoding := alphabetWordBitEncoding)
    (rawFunction := numericRawCodeStatementWord)
    (inputMap := RawCode.toNumeric)
    (function := id)
    rawCode_toNumeric_encode
    (fun code => by
      simp [numericRawCodeStatementWord_toNumeric,
        alphabetWordBitEncoding])
    numericRawCodeSerializerProgram.polytime

theorem rawCode_official_serializer_outputSize :
    PolynomialOutputSize rawCodeBitEncoding
      (bitizedEncoding encodeRawCode encodeRawCode_injective)
      (id : RawCode → RawCode) := by
  exact PolynomialOutputSize.transport_encoding
    (rawInputEncoding := numericCodeBitEncoding)
    (rawOutputEncoding := alphabetWordBitEncoding)
    (rawFunction := numericRawCodeStatementWord)
    (inputMap := RawCode.toNumeric)
    (function := id)
    rawCode_toNumeric_encode
    (fun code => by
      simp [numericRawCodeStatementWord_toNumeric,
        alphabetWordBitEncoding])
    numericRawCodeSerializerProgram.outputSize

/-- The representation conversion as a composable program. -/
noncomputable def rawCodeOfficialSerializerProgram :
    Program RawCode RawCode rawCodeBitEncoding
      (bitizedEncoding encodeRawCode encodeRawCode_injective) where
  run := id
  outputSize := rawCode_official_serializer_outputSize
  polytime := rawCode_official_serializer_polytime

end Undec.Core.Holant.Bridge
