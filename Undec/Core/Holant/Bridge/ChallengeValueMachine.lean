module

public import Undec.Core.Holant.Bridge.ChallengeRationalListMachine
public import Undec.Core.Holant.Bridge.ChallengeFieldArithmetic
public import Mathlib.Tactic

/-!
# Complete fixed-field value translation

The statement encodes each presented-field value as a bracketed list of
rational coordinates. The rational-list translators and the exact finite-Pi
encoding equality give both standard TM2 directions. Fixed three-bit
alphabet adapters then supply the two Boolean representation witnesses
required by `ValueEncodingAdapters`.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

/-- The raw statement value word translates to canonical rational-coordinate
bits in polynomial time for every fixed presentation. -/
theorem statementValueToCoordinatesPolytime
    {d : ℕ} (P : Presentation d) :
    Nonempty
      (Turing.TM2ComputableInPolyTime
        (encodeValue P) P.bitEncoding.encode
        (id : P.K → P.K)) := by
  obtain ⟨witness⟩ :=
    statementRationalListToCanonicalPolytime
  refine ⟨{
    tm := witness.tm
    inputAlphabet := witness.inputAlphabet
    outputAlphabet := witness.outputAlphabet
    time := witness.time
    outputsFun := ?_
  }⟩
  intro value
  have hvector := rationalVector_encode_eq_list
    P.dimension (P.coordinates value)
  simpa only [encodeValue,
    P.bitEncoding_encode, hvector,
    id_eq] using
      witness.outputsFun
        (List.ofFn (P.coordinates value))

/-- Canonical rational-coordinate bits translate to the raw statement
value word in polynomial time. -/
theorem coordinatesToStatementValuePolytime
    {d : ℕ} (P : Presentation d) :
    Nonempty
      (Turing.TM2ComputableInPolyTime
        P.bitEncoding.encode (encodeValue P)
        (id : P.K → P.K)) := by
  obtain ⟨witness⟩ :=
    canonicalRationalListToStatementPolytime
  refine ⟨{
    tm := witness.tm
    inputAlphabet := witness.inputAlphabet
    outputAlphabet := witness.outputAlphabet
    time := witness.time
    outputsFun := ?_
  }⟩
  intro value
  have hvector := rationalVector_encode_eq_list
    P.dimension (P.coordinates value)
  simpa only [encodeValue,
    P.bitEncoding_encode, hvector,
    id_eq] using
      witness.outputsFun
        (List.ofFn (P.coordinates value))

/-- The challenge's three-bit value word translates to the exact
coordinate bit encoding in polynomial time. -/
theorem bitizedValueToCoordinatesPolytime
    {d : ℕ} (P : Presentation d) :
    PolytimeComputable
      (valueBitEncoding P) P.bitEncoding
      (id : P.K → P.K) := by
  have hbound (value : P.K) :
      (encodeValue P value).length ≤
        Polynomial.X.eval
          ((valueBitEncoding P).encode value).length := by
    simp [valueBitEncoding, bitizedEncoding_encode,
      encodeAlphabetWord_length]
    omega
  change Nonempty
    (Turing.TM2ComputableInPolyTime
      (bitizedEncoding (encodeValue P)
        (encodeValue_injective P)).encode
      P.bitEncoding.encode
      (fun value : P.K => value))
  simpa only [Function.comp_def, id_eq] using
    (tm2Polytime_comp_of_output_length
      ⟨AlphabetDecodeMachine.unbitizeInputWitness
        (encodeValue P) (encodeValue_injective P)⟩
      (statementValueToCoordinatesPolytime P)
      Polynomial.X hbound)

/-- Exact coordinate bits translate to the challenge's three-bit value
word in polynomial time. -/
theorem coordinatesToBitizedValuePolytime
    {d : ℕ} (P : Presentation d) :
    PolytimeComputable
      P.bitEncoding (valueBitEncoding P)
      (id : P.K → P.K) := by
  have hbound (value : P.K) :
      (encodeValue P value).length ≤
        (Polynomial.C 4 * Polynomial.X).eval
          (P.bitEncoding.encode value).length := by
    have h :=
      encodeValue_length_le_four_coordinateRatBitEncoding_size
        P value
    rw [coordinateRatBitEncoding_eq_bitEncoding] at h
    simpa [BitEncoding.size] using h
  change Nonempty
    (Turing.TM2ComputableInPolyTime
      P.bitEncoding.encode
      (bitizedEncoding (encodeValue P)
        (encodeValue_injective P)).encode
      (fun value : P.K => value))
  simpa only [Function.comp_def, id_eq] using
    (tm2Polytime_comp_of_output_length
      (coordinatesToStatementValuePolytime P)
      ⟨AlphabetMachine.bitizeOutputWitness
        (encodeValue P) (encodeValue_injective P)⟩
      (Polynomial.C 4 * Polynomial.X) hbound)

/-- The two missing value-translation machines are now constructed for
every fixed presentation. This closes the encoding premise of all six
transferred field arithmetic programs. -/
theorem presentationValueEncodingAdapters
    {d : ℕ} (P : Presentation d) :
    ValueEncodingAdapters P where
  toCoordinates := bitizedValueToCoordinatesPolytime P
  toStatement := coordinatesToBitizedValuePolytime P

/-- All field arithmetic endpoints are now unconditional under the
challenge's bitized value encoding. -/
noncomputable def bitizedFieldAdditionProgram
    {d : ℕ} (P : Presentation d) :
    Program (P.K × P.K) P.K
      (prodBitEncoding (valueBitEncoding P)
        (valueBitEncoding P))
      (valueBitEncoding P) :=
  (presentationValueEncodingAdapters P).additionProgram

noncomputable def bitizedFieldNegationProgram
    {d : ℕ} (P : Presentation d) :
    Program P.K P.K
      (valueBitEncoding P) (valueBitEncoding P) :=
  (presentationValueEncodingAdapters P).negationProgram

noncomputable def bitizedFieldSubtractionProgram
    {d : ℕ} (P : Presentation d) :
    Program (P.K × P.K) P.K
      (prodBitEncoding (valueBitEncoding P)
        (valueBitEncoding P))
      (valueBitEncoding P) :=
  (presentationValueEncodingAdapters P).subtractionProgram

noncomputable def bitizedFieldMultiplicationProgram
    {d : ℕ} (P : Presentation d) :
    Program (P.K × P.K) P.K
      (prodBitEncoding (valueBitEncoding P)
        (valueBitEncoding P))
      (valueBitEncoding P) :=
  (presentationValueEncodingAdapters P).multiplicationProgram

noncomputable def bitizedFieldInverseProgram
    {d : ℕ} (P : Presentation d) :
    Program P.K P.K
      (valueBitEncoding P) (valueBitEncoding P) :=
  (presentationValueEncodingAdapters P).inverseProgram

noncomputable def bitizedFieldDivisionProgram
    {d : ℕ} (P : Presentation d) :
    Program (P.K × P.K) P.K
      (prodBitEncoding (valueBitEncoding P)
        (valueBitEncoding P))
      (valueBitEncoding P) :=
  (presentationValueEncodingAdapters P).divisionProgram

@[simp] theorem bitizedFieldAdditionProgram_run
    {d : ℕ} (P : Presentation d) (left right : P.K) :
    (bitizedFieldAdditionProgram P).run (left, right) =
      left + right :=
  rfl

@[simp] theorem bitizedFieldNegationProgram_run
    {d : ℕ} (P : Presentation d) (value : P.K) :
    (bitizedFieldNegationProgram P).run value = -value :=
  rfl

@[simp] theorem bitizedFieldSubtractionProgram_run
    {d : ℕ} (P : Presentation d) (left right : P.K) :
    (bitizedFieldSubtractionProgram P).run (left, right) =
      left - right :=
  rfl

@[simp] theorem bitizedFieldMultiplicationProgram_run
    {d : ℕ} (P : Presentation d) (left right : P.K) :
    (bitizedFieldMultiplicationProgram P).run (left, right) =
      left * right :=
  rfl

@[simp] theorem bitizedFieldInverseProgram_run
    {d : ℕ} (P : Presentation d) (value : P.K) :
    (bitizedFieldInverseProgram P).run value = value⁻¹ :=
  rfl

@[simp] theorem bitizedFieldDivisionProgram_run
    {d : ℕ} (P : Presentation d) (left right : P.K) :
    (bitizedFieldDivisionProgram P).run (left, right) =
      left / right :=
  rfl

end Undec.Core.Holant.Bridge
