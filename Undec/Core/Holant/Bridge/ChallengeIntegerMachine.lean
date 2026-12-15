module

public import Undec.Core.Holant.Bridge.ChallengeNaturalMachine
public import Undec.Core.Holant.Bridge.ChallengeArithmeticEncoding
public import Undec.Core.Holant.Complexity.Structured.IntegerArithmetic
public import Undec.Core.Holant.Complexity.TM2.Composition
public import Mathlib.Tactic

/-!
# Machine translation of signed integer words

The statement writes a sign bit followed by the absolute magnitude. The
integrated integer encoding writes a constructor bit followed by `negSucc`
payload bits. A finite symbol map and a one-step product framer expose the
statement word as a signed-magnitude pair. The proved magnitude arithmetic
then converts to and from the integrated integer code.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Complexity.TM2SymbolMap
open Undec.Core.Holant.Complexity.TM2IntegerTag

local notation "magnitudeEncoding" =>
  prodBitEncoding boolBitEncoding natBitEncoding

/-- Boolean source word underlying the statement's sign-and-absolute-value
integer code. -/
def signedMagnitudeWord (value : ℤ) : List Bool :=
  (integerSignedMagnitude value).1 ::
    natBitEncoding.encode (integerSignedMagnitude value).2

@[simp] theorem encodeInt_map_bitOfAlphabet (value : ℤ) :
    (encodeInt value).map bitOfAlphabet =
      signedMagnitudeWord value := by
  cases value with
  | ofNat magnitude =>
      simp [encodeInt, signedMagnitudeWord,
        encodeNat, integerSignedMagnitude,
        tagPayloadToMagnitude, TM2IntegerTag.tagPayload,
        List.map_map, Function.comp_def]
  | negSucc predecessor =>
      simp [encodeInt, signedMagnitudeWord,
        encodeNat, integerSignedMagnitude,
        tagPayloadToMagnitude, TM2IntegerTag.tagPayload,
        List.map_map, Function.comp_def]

@[simp] theorem signedMagnitudeWord_map_bit
    (value : ℤ) :
    (signedMagnitudeWord value).map Computability.Γ'.bit =
      encodeInt value := by
  cases value with
  | ofNat magnitude =>
      simp [encodeInt, signedMagnitudeWord,
        encodeNat, integerSignedMagnitude,
        tagPayloadToMagnitude, TM2IntegerTag.tagPayload]
  | negSucc predecessor =>
      simp [encodeInt, signedMagnitudeWord,
        encodeNat, integerSignedMagnitude,
        tagPayloadToMagnitude, TM2IntegerTag.tagPayload]

@[simp] theorem signedMagnitudeWord_length (value : ℤ) :
    (signedMagnitudeWord value).length =
      (encodeInt value).length := by
  have h := congrArg List.length
    (signedMagnitudeWord_map_bit value)
  simpa only [List.length_map] using h

/-- Remove the statement alphabet's `.bit` tags from an integer word. -/
noncomputable def statementIntegerToBitsWitness :
    Turing.TM2ComputableInPolyTime
      encodeInt signedMagnitudeWord
      (id : ℤ → ℤ) where
  tm := (mapWordPolytimeWitness bitOfAlphabet).tm
  inputAlphabet :=
    (mapWordPolytimeWitness bitOfAlphabet).inputAlphabet
  outputAlphabet :=
    (mapWordPolytimeWitness bitOfAlphabet).outputAlphabet
  time := (mapWordPolytimeWitness bitOfAlphabet).time
  outputsFun value := by
    simpa only [id_eq, encodeInt_map_bitOfAlphabet] using
      (mapWordPolytimeWitness bitOfAlphabet).outputsFun
        (encodeInt value)

/-- Retag a signed-magnitude Boolean word as statement symbols. -/
noncomputable def bitsToStatementIntegerWitness :
    Turing.TM2ComputableInPolyTime
      signedMagnitudeWord encodeInt
      (id : ℤ → ℤ) where
  tm := encodeBitsPolytimeWitness.tm
  inputAlphabet := encodeBitsPolytimeWitness.inputAlphabet
  outputAlphabet := encodeBitsPolytimeWitness.outputAlphabet
  time := encodeBitsPolytimeWitness.time
  outputsFun value := by
    simpa only [id_eq, encodeBits,
      signedMagnitudeWord_map_bit] using
      encodeBitsPolytimeWitness.outputsFun
        (signedMagnitudeWord value)

/-- The three-bit product prefix is exactly the framed signed-magnitude
encoding. -/
@[simp] theorem magnitudeEncoding_encode
    (value : ℤ) :
    (magnitudeEncoding).encode
        (integerSignedMagnitude value) =
      false :: (integerSignedMagnitude value).1 ::
        true :: natBitEncoding.encode
          (integerSignedMagnitude value).2 := by
  simp [prodBitEncoding_encode,
    productFirstFrame, boolBitEncoding_encode]

/-- One standard TM2 step frames the statement's raw sign and magnitude
as the integrated Boolean product. -/
noncomputable def signedMagnitudeFrameWitness :
    Turing.TM2ComputableInPolyTime
      signedMagnitudeWord (magnitudeEncoding).encode
      integerSignedMagnitude where
  tm := toProductMachine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun value := by
    unfold Turing.TM2OutputsInTime
    simpa [signedMagnitudeWord] using
      toProduct_run (integerSignedMagnitude value).1
        (natBitEncoding.encode
          (integerSignedMagnitude value).2)

/-- The product frame costs exactly two more bits than the raw sign and
magnitude word. -/
theorem magnitudeEncoding_length_eq
    (value : ℤ) :
    ((magnitudeEncoding).encode
      (integerSignedMagnitude value)).length =
        (signedMagnitudeWord value).length + 2 := by
  rw [magnitudeEncoding_encode]
  simp [signedMagnitudeWord]

/-- Decode a framed Boolean sign-and-magnitude pair into its raw word. -/
noncomputable def signedMagnitudeUnframeWitness :
    Turing.TM2ComputableInPolyTime
      (magnitudeEncoding).encode
      (fun pair : Bool × ℕ =>
        pair.1 :: natBitEncoding.encode pair.2)
      (id : Bool × ℕ → Bool × ℕ) where
  tm := fromProductMachine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun pair := by
    unfold Turing.TM2OutputsInTime
    rcases pair with ⟨sign, magnitude⟩
    cases sign <;>
      simpa [prodBitEncoding_encode,
        productFirstFrame, boolBitEncoding_encode] using
          fromProduct_run _ (natBitEncoding.encode magnitude)

/-- The signed-magnitude circuit's existing TM2, viewed as a recoding of
the same integer rather than as a change of semantic type. -/
noncomputable def canonicalIntegerToMagnitudeFrameWitness :
    Turing.TM2ComputableInPolyTime
      intBitEncoding.encode
      (fun value : ℤ => (magnitudeEncoding).encode
        (integerSignedMagnitude value))
      (id : ℤ → ℤ) := by
  let witness := Classical.choice
    integerSignedMagnitudeProgram.polytime
  exact
    { tm := witness.tm
      inputAlphabet := witness.inputAlphabet
      outputAlphabet := witness.outputAlphabet
      time := witness.time
      outputsFun := by
        intro value
        simpa only [id_eq,
          integerSignedMagnitudeProgram_run] using
          witness.outputsFun value }

/-- Removing the product frame from a signed-magnitude encoding retains
the same integer. -/
noncomputable def magnitudeFrameToRawIntegerWitness :
    Turing.TM2ComputableInPolyTime
      (fun value : ℤ => (magnitudeEncoding).encode
        (integerSignedMagnitude value))
      signedMagnitudeWord
      (id : ℤ → ℤ) where
  tm := fromProductMachine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun value := by
    unfold Turing.TM2OutputsInTime
    simpa [signedMagnitudeWord,
      magnitudeEncoding_encode] using
      fromProduct_run (integerSignedMagnitude value).1
        (natBitEncoding.encode
          (integerSignedMagnitude value).2)

/-- Polynomial-time conversion of one statement integer word to the
integrated canonical integer code. -/
theorem statementIntegerToCanonicalPolytime :
    Nonempty
      (Turing.TM2ComputableInPolyTime
        encodeInt intBitEncoding.encode
        (id : ℤ → ℤ)) := by
  have framed :
      Nonempty
        (Turing.TM2ComputableInPolyTime
          encodeInt (magnitudeEncoding).encode
          integerSignedMagnitude) := by
    simpa only [Function.comp_def, id_eq] using
      (tm2Polytime_comp_of_output_length
        ⟨statementIntegerToBitsWitness⟩
        ⟨signedMagnitudeFrameWitness⟩
        Polynomial.X
        (by intro value
            simp [signedMagnitudeWord_length]))
  have bound (value : ℤ) :
      ((magnitudeEncoding).encode
        (integerSignedMagnitude value)).length ≤
          (Polynomial.X + Polynomial.C 2).eval
            (encodeInt value).length := by
    rw [magnitudeEncoding_length_eq,
      signedMagnitudeWord_length]
    simp
  have complete :=
    tm2Polytime_comp_of_output_length
      framed integerOfSignedMagnitudeProgram.polytime
      (Polynomial.X + Polynomial.C 2) bound
  change Nonempty
    (Turing.TM2ComputableInPolyTime
      encodeInt intBitEncoding.encode
      (fun value : ℤ => value))
  simpa [Function.comp_def,
    integerOfSignedMagnitudeProgram_run,
    integerOfSignedMagnitude_signedMagnitude] using complete

/-- Polynomial-time conversion of one integrated canonical integer code
to the statement's sign-and-absolute-value word. -/
theorem canonicalIntegerToStatementPolytime :
    Nonempty
      (Turing.TM2ComputableInPolyTime
        intBitEncoding.encode encodeInt
        (id : ℤ → ℤ)) := by
  obtain ⟨bound, hbound⟩ :=
    integerSignedMagnitudeProgram.outputSize.exists_polynomial_majorant
  have unframed :
      Nonempty
        (Turing.TM2ComputableInPolyTime
          intBitEncoding.encode signedMagnitudeWord
          (id : ℤ → ℤ)) := by
    change Nonempty
      (Turing.TM2ComputableInPolyTime
        intBitEncoding.encode signedMagnitudeWord
        (fun value : ℤ => value))
    simpa only [Function.comp_def, id_eq] using
      (tm2Polytime_comp_of_output_length
        ⟨canonicalIntegerToMagnitudeFrameWitness⟩
        ⟨magnitudeFrameToRawIntegerWitness⟩
        bound hbound)
  have hword (value : ℤ) :
      (signedMagnitudeWord value).length ≤
        (Polynomial.X + Polynomial.C 1).eval
          (intBitEncoding.encode value).length := by
    rw [signedMagnitudeWord_length]
    have h :=
      encodeInt_length_le_intBitEncoding_size_add_one value
    simpa [BitEncoding.size] using h
  change Nonempty
    (Turing.TM2ComputableInPolyTime
      intBitEncoding.encode encodeInt
      (fun value : ℤ => value))
  simpa only [Function.comp_def, id_eq] using
    (tm2Polytime_comp_of_output_length
      unframed ⟨bitsToStatementIntegerWitness⟩
      (Polynomial.X + Polynomial.C 1) hword)

/-- A decodable Boolean signed-magnitude representation of integers. It
uses the raw bits underlying the statement's alphabet word. -/
noncomputable def signedMagnitudeBitEncoding : BitEncoding ℤ where
  encode := signedMagnitudeWord
  decode bits :=
    match bits with
    | [] => none
    | sign :: magnitudeBits =>
        (natBitEncoding.decode magnitudeBits).map
          (fun magnitude =>
            integerOfSignedMagnitude (sign, magnitude))
  decode_encode value := by
    change
      ((natBitEncoding.decode
        (natBitEncoding.encode
          (integerSignedMagnitude value).2)).map
          (fun magnitude =>
            integerOfSignedMagnitude
              ((integerSignedMagnitude value).1,
                magnitude))) = some value
    rw [natBitEncoding.decode_encode]
    have hmag :
        (integerSignedMagnitude value).2 =
          value.natAbs := by
      cases value <;> rfl
    simpa only [Option.map_some,
      ← hmag, Prod.mk.eta] using
      congrArg some
        (integerOfSignedMagnitude_signedMagnitude value)

/-- The first magnitude framing step followed by the existing signed
magnitude arithmetic converts raw statement bits to the canonical integer
code. -/
theorem signedMagnitudeToCanonicalPolytime :
    PolytimeComputable
      signedMagnitudeBitEncoding intBitEncoding
      (id : ℤ → ℤ) := by
  have bound (value : ℤ) :
      ((magnitudeEncoding).encode
        (integerSignedMagnitude value)).length ≤
          (Polynomial.X + Polynomial.C 2).eval
            (signedMagnitudeWord value).length := by
    rw [magnitudeEncoding_length_eq]
    simp
  have result :=
    tm2Polytime_comp_of_output_length
      ⟨signedMagnitudeFrameWitness⟩
      integerOfSignedMagnitudeProgram.polytime
      (Polynomial.X + Polynomial.C 2) bound
  change Nonempty
    (Turing.TM2ComputableInPolyTime
      signedMagnitudeWord intBitEncoding.encode
      (fun value : ℤ => value))
  simpa [Function.comp_def,
    integerOfSignedMagnitudeProgram_run,
    integerOfSignedMagnitude_signedMagnitude] using result

/-- The canonical integer circuit and one unframing step recover the raw
signed-magnitude bits. -/
theorem canonicalToSignedMagnitudePolytime :
    PolytimeComputable
      intBitEncoding signedMagnitudeBitEncoding
      (id : ℤ → ℤ) := by
  obtain ⟨bound, hbound⟩ :=
    integerSignedMagnitudeProgram.outputSize.exists_polynomial_majorant
  change Nonempty
    (Turing.TM2ComputableInPolyTime
      intBitEncoding.encode signedMagnitudeWord
      (fun value : ℤ => value))
  simpa only [Function.comp_def, id_eq] using
    (tm2Polytime_comp_of_output_length
      ⟨canonicalIntegerToMagnitudeFrameWitness⟩
      ⟨magnitudeFrameToRawIntegerWitness⟩
      bound hbound)

noncomputable def signedMagnitudeToCanonicalProgram :
    Program ℤ ℤ
      signedMagnitudeBitEncoding intBitEncoding where
  run := id
  outputSize := by
    refine ⟨1, 1, ?_⟩
    intro value
    have h :=
      intBitEncoding_size_le_encodeInt_length value
    rw [← signedMagnitudeWord_length] at h
    simp only [id_eq, pow_one, one_mul]
    change intBitEncoding.size value ≤
      (signedMagnitudeWord value).length + 1
    omega
  polytime := signedMagnitudeToCanonicalPolytime

noncomputable def canonicalToSignedMagnitudeProgram :
    Program ℤ ℤ
      intBitEncoding signedMagnitudeBitEncoding where
  run := id
  outputSize := by
    refine ⟨1, 1, ?_⟩
    intro value
    have h :=
      encodeInt_length_le_intBitEncoding_size_add_one value
    rw [← signedMagnitudeWord_length] at h
    simp only [id_eq, pow_one, one_mul]
    change (signedMagnitudeWord value).length ≤
      intBitEncoding.size value + 1
    exact h
  polytime := canonicalToSignedMagnitudePolytime

end Undec.Core.Holant.Bridge
