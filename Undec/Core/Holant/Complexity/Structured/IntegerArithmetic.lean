module

public import Undec.Core.Holant.Complexity.Structured.Conditional
public import Undec.Core.Holant.Complexity.Structured.Natural
public import Undec.Core.Holant.Complexity.Structured.NaturalMultiplication
public import Undec.Core.Holant.Complexity.Structured.ProductRouting
public import Undec.Core.Holant.Complexity.TM2.IntegerTag

/-!
# Structured signed-integer representation

The canonical integer code carries a constructor tag and a natural payload.
The two finite tag transcoders expose that payload to ordinary product
routing. Negative values use `negSucc`, so conversion to a signed magnitude
adds one to the negative payload.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

local notation "taggedNaturalEncoding" =>
  prodBitEncoding boolBitEncoding natBitEncoding

/-- Treat a canonical natural as a nonnegative integer by adding one
constructor bit. -/
def naturalToInteger :
    Program ℕ ℤ natBitEncoding intBitEncoding where
  run := fun value => (value : ℤ)
  outputSize :=
    TM2IntegerTag.naturalToInteger_polynomialOutputSize
  polytime :=
    TM2IntegerTag.naturalToInteger_polytime

@[simp] theorem naturalToInteger_run (value : ℕ) :
    naturalToInteger.run value = (value : ℤ) :=
  rfl

/-- Expose the constructor tag and payload of an integer. -/
def integerTagPayload :
    Program ℤ (Bool × ℕ)
      intBitEncoding taggedNaturalEncoding where
  run := TM2IntegerTag.tagPayload
  outputSize :=
    TM2IntegerTag.toProduct_polynomialOutputSize
  polytime :=
    TM2IntegerTag.toProduct_polytime

/-- Reassemble an integer from its constructor tag and payload. -/
def integerFromTagPayload :
    Program (Bool × ℕ) ℤ
      taggedNaturalEncoding intBitEncoding where
  run := TM2IntegerTag.fromTagPayload
  outputSize :=
    TM2IntegerTag.fromProduct_polynomialOutputSize
  polytime :=
    TM2IntegerTag.fromProduct_polytime

@[simp] theorem integerFromTagPayload_integerTagPayload
    (value : ℤ) :
    integerFromTagPayload.run
        (integerTagPayload.run value) = value :=
  TM2IntegerTag.fromTagPayload_tagPayload value

/-- For a negative integer, the `negSucc` payload is one below its absolute
value. Positive integers keep their payload literally. -/
def tagPayloadToMagnitude
    (input : Bool × ℕ) : Bool × ℕ :=
  (input.1, if input.1 then input.2 + 1 else input.2)

noncomputable def tagPayloadToMagnitudeProgram :
    Program (Bool × ℕ) (Bool × ℕ)
      taggedNaturalEncoding taggedNaturalEncoding := by
  let sign := projectFirst boolBitEncoding natBitEncoding
  let payload := projectSecond boolBitEncoding natBitEncoding
  let successorPayload := successor.comp payload
  let magnitude :=
    (selectByBool natBitEncoding).comp
      (sign.fanout (successorPayload.fanout payload))
  exact
    (sign.fanout magnitude).transport
      tagPayloadToMagnitude
      (by
        rintro ⟨tag, value⟩
        cases tag <;>
          simp [sign, payload, successorPayload,
            magnitude, tagPayloadToMagnitude])

@[simp] theorem tagPayloadToMagnitudeProgram_run
    (input : Bool × ℕ) :
    tagPayloadToMagnitudeProgram.run input =
      tagPayloadToMagnitude input :=
  rfl

/-- Signed magnitude of an integer, with the sign bit true precisely on
negative values. Zero uses the positive sign. -/
def integerSignedMagnitude (value : ℤ) : Bool × ℕ :=
  tagPayloadToMagnitude (TM2IntegerTag.tagPayload value)

noncomputable def integerSignedMagnitudeProgram :
    Program ℤ (Bool × ℕ)
      intBitEncoding taggedNaturalEncoding :=
  (tagPayloadToMagnitudeProgram.comp
    integerTagPayload).transport
      integerSignedMagnitude (fun _ => rfl)

@[simp] theorem integerSignedMagnitudeProgram_run
    (value : ℤ) :
    integerSignedMagnitudeProgram.run value =
      integerSignedMagnitude value :=
  rfl

@[simp] theorem integerSignedMagnitude_ofNat
    (value : ℕ) :
    integerSignedMagnitude (Int.ofNat value) =
      (false, value) :=
  rfl

@[simp] theorem integerSignedMagnitude_negSucc
    (value : ℕ) :
    integerSignedMagnitude (Int.negSucc value) =
      (true, value + 1) :=
  rfl

/-- Negative zero is canonically converted to ordinary zero. All other
negative magnitudes become `negSucc` payloads by subtracting one. -/
def magnitudeToTagPayload (input : Bool × ℕ) : Bool × ℕ :=
  let active := input.1 && decide (0 < input.2)
  (active, if active then input.2 - 1 else input.2)

noncomputable def magnitudeToTagPayloadProgram :
    Program (Bool × ℕ) (Bool × ℕ)
      taggedNaturalEncoding taggedNaturalEncoding := by
  let sign := projectFirst boolBitEncoding natBitEncoding
  let magnitude := projectSecond boolBitEncoding natBitEncoding
  let zero := constant taggedNaturalEncoding natBitEncoding 0
  let positive :=
    lessThan.comp (zero.fanout magnitude)
  let boolAnd :=
    ofFiniteDomain
      (prodBitEncoding boolBitEncoding boolBitEncoding)
      boolBitEncoding
      (fun pair : Bool × Bool => pair.1 && pair.2)
  let active := boolAnd.comp (sign.fanout positive)
  let predecessor :=
    subtractSucc.comp (magnitude.fanout zero)
  let payload :=
    (selectByBool natBitEncoding).comp
      (active.fanout (predecessor.fanout magnitude))
  exact
    (active.fanout payload).transport
      magnitudeToTagPayload
      (by
        rintro ⟨tag, value⟩
        cases tag <;>
          simp [active, positive, boolAnd, sign,
            magnitude, zero, predecessor, payload,
            magnitudeToTagPayload])

@[simp] theorem magnitudeToTagPayloadProgram_run
    (input : Bool × ℕ) :
    magnitudeToTagPayloadProgram.run input =
      magnitudeToTagPayload input :=
  rfl

/-- Canonical integer represented by a sign and an absolute magnitude. -/
def integerOfSignedMagnitude (input : Bool × ℕ) : ℤ :=
  TM2IntegerTag.fromTagPayload
    (magnitudeToTagPayload input)

noncomputable def integerOfSignedMagnitudeProgram :
    Program (Bool × ℕ) ℤ
      taggedNaturalEncoding intBitEncoding :=
  (integerFromTagPayload.comp
    magnitudeToTagPayloadProgram).transport
      integerOfSignedMagnitude (fun _ => rfl)

@[simp] theorem integerOfSignedMagnitudeProgram_run
    (value : Bool × ℕ) :
    integerOfSignedMagnitudeProgram.run value =
      integerOfSignedMagnitude value :=
  rfl

@[simp] theorem integerOfSignedMagnitude_ofNat
    (value : ℕ) :
    integerOfSignedMagnitude (false, value) =
      Int.ofNat value :=
  rfl

@[simp] theorem integerOfSignedMagnitude_zero :
    integerOfSignedMagnitude (true, 0) = 0 :=
  rfl

@[simp] theorem integerOfSignedMagnitude_negSucc
    (value : ℕ) :
    integerOfSignedMagnitude (true, value + 1) =
      Int.negSucc value := by
  simp [integerOfSignedMagnitude,
    magnitudeToTagPayload,
    TM2IntegerTag.fromTagPayload]

theorem integerOfSignedMagnitude_true
    (value : ℕ) :
    integerOfSignedMagnitude (true, value) =
      -(value : ℤ) := by
  cases value with
  | zero => rfl
  | succ value =>
      rw [integerOfSignedMagnitude_negSucc]
      simp [Int.negSucc_eq]

@[simp] theorem integerOfSignedMagnitude_signedMagnitude
    (value : ℤ) :
    integerOfSignedMagnitude
        (integerSignedMagnitude value) = value := by
  cases value with
  | ofNat value => rfl
  | negSucc value =>
      exact integerOfSignedMagnitude_negSucc value

/-- Multiplying signed magnitudes combines sign bits by XOR and multiplies
their absolute magnitudes. -/
theorem integerOfSignedMagnitude_mul
    (first second : Bool × ℕ) :
    integerOfSignedMagnitude
        (decide (first.1 ≠ second.1),
          first.2 * second.2) =
      integerOfSignedMagnitude first *
        integerOfSignedMagnitude second := by
  rcases first with ⟨firstSign, firstMagnitude⟩
  rcases second with ⟨secondSign, secondMagnitude⟩
  cases firstSign <;> cases secondSign <;>
    simp [integerOfSignedMagnitude_true,
      integerOfSignedMagnitude_ofNat,
      Nat.cast_mul]

/-- Exact integer multiplication with a standard TM2 certificate. The
machine composition routes sign bits, uses the natural multiplier on absolute
magnitudes, and converts the result to the canonical integer code. -/
noncomputable def integerMultiplication :
    Program (ℤ × ℤ) ℤ
      (prodBitEncoding intBitEncoding intBitEncoding)
      intBitEncoding := by
  let inputs :=
    integerSignedMagnitudeProgram.parallel
      integerSignedMagnitudeProgram
  let first :=
    projectFirst taggedNaturalEncoding taggedNaturalEncoding
  let second :=
    projectSecond taggedNaturalEncoding taggedNaturalEncoding
  let firstSign :=
    (projectFirst boolBitEncoding natBitEncoding).comp first
  let secondSign :=
    (projectFirst boolBitEncoding natBitEncoding).comp second
  let firstMagnitude :=
    (projectSecond boolBitEncoding natBitEncoding).comp first
  let secondMagnitude :=
    (projectSecond boolBitEncoding natBitEncoding).comp second
  let xor :=
    ofFiniteDomain
      (prodBitEncoding boolBitEncoding boolBitEncoding)
      boolBitEncoding
      (fun signs : Bool × Bool =>
        decide (signs.1 ≠ signs.2))
  let productSign :=
    xor.comp (firstSign.fanout secondSign)
  let productMagnitude :=
    multiplication.comp
      (firstMagnitude.fanout secondMagnitude)
  let signedProduct :=
    productSign.fanout productMagnitude
  exact
    (integerOfSignedMagnitudeProgram.comp
      (signedProduct.comp inputs)).transport
        (fun input => input.1 * input.2)
        (by
          rintro ⟨left, right⟩
          have h :=
            integerOfSignedMagnitude_mul
              (integerSignedMagnitude left)
              (integerSignedMagnitude right)
          simpa [inputs, first, second, firstSign,
            secondSign, firstMagnitude, secondMagnitude,
            xor, productSign, productMagnitude,
            signedProduct] using h)

@[simp] theorem integerMultiplication_run
    (left right : ℤ) :
    integerMultiplication.run (left, right) =
      left * right :=
  rfl

end Undec.Core.Holant.Complexity.Structured
