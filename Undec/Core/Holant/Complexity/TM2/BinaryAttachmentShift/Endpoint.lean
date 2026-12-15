module

public import Undec.Core.Holant.Complexity.TM2.BinaryAddition
public import Undec.Core.Holant.Complexity.TM2.BinaryAttachmentShift.Bounds
public import Undec.Core.Holant.Complexity.TM2.Composition

/-!
# Standard endpoint for one parity-selected attachment shift

The preparation machine is first packaged at the standard TM2 endpoint.
It is then composed, through Undec.Core.Holant’s independently audited size-aware
composition theorem, with zero-carry binary addition.  The result is a
single explicit witness for

```text
entry + 2 * selectedOffset
```

on arbitrary little-endian words.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryAttachmentShift

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- Explicit standard witness for the preparation phase. -/
noncomputable def prepareWordsPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      inputEncoding.encode
      additionInputEncoding.encode
      prepareWords where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := preparationTimePolynomial
  outputsFun words := by
    rcases words with ⟨⟨vertex, boundary⟩, entry⟩
    unfold Turing.TM2OutputsInTime
    have run :=
      EvalsToInTime.mono
        (secondBound :=
          preparationTimePolynomial.eval
            (inputEncoding.encode
              ((vertex, boundary), entry)).length)
        (prepareWords_evalsInTime
          vertex boundary entry)
        (by
          simpa [BitEncoding.size] using
            preparationTime_le
              vertex boundary entry)
    convert run using 1 <;> simp

/-- Preparation reaches the standard endpoint. -/
theorem prepareWords_polytime :
    PolytimeComputable
      inputEncoding additionInputEncoding
      prepareWords :=
  ⟨prepareWordsPolytimeWitness⟩

/-- Concrete polynomial majorant for the intermediate addition word. -/
noncomputable def prepareOutputPolynomial :
    Polynomial ℕ :=
  Polynomial.C 2 * (Polynomial.X + 1)

@[simp]
theorem prepareOutputPolynomial_eval
    (inputSize : ℕ) :
    prepareOutputPolynomial.eval inputSize =
      2 * (inputSize + 1) := by
  simp [prepareOutputPolynomial]

/-- The explicit intermediate polynomial bounds preparation output. -/
theorem prepareWords_size_le_polynomial
    (words : InputWords) :
    additionInputEncoding.size (prepareWords words) ≤
      prepareOutputPolynomial.eval
        (inputEncoding.size words) := by
  rcases words with ⟨⟨vertex, boundary⟩, entry⟩
  simpa using
    prepareWords_size_le vertex boundary entry

/-- Raw parity-selected shift after the prepared binary addition. -/
def shiftWords
    (words : InputWords) : List Bool :=
  TM2BinaryAddition.sumWords false
    (prepareWords words)

/-- Explicit composed standard witness for one raw attachment shift. -/
noncomputable def shiftWordsPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      inputEncoding.encode
      bitstringEncoding.encode
      shiftWords := by
  let composed :=
    TM2Composition.composeWitness
      inputEncoding.encode additionInputEncoding.encode
      bitstringEncoding.encode
      prepareWords
      (TM2BinaryAddition.sumWords false)
      prepareWordsPolytimeWitness
      (TM2BinaryAddition.sumWordsPolytimeWitness false)
      prepareOutputPolynomial
      prepareWords_size_le_polynomial
  change
    Turing.TM2ComputableInPolyTime
      inputEncoding.encode
      bitstringEncoding.encode
      (fun words =>
        TM2BinaryAddition.sumWords false
          (prepareWords words))
  exact composed

/-- Raw attachment shifting has polynomial output growth. -/
theorem shiftWords_polynomialOutputSize :
    PolynomialOutputSize
      inputEncoding bitstringEncoding shiftWords := by
  change
    PolynomialOutputSize
      inputEncoding bitstringEncoding
      (fun words =>
        TM2BinaryAddition.sumWords false
          (prepareWords words))
  exact
    (TM2BinaryAddition.sumWords_polynomialOutputSize false).comp
      prepareWords_polynomialOutputSize

/-- Raw attachment shifting reaches the standard polynomial-time endpoint. -/
theorem shiftWords_polytime :
    PolytimeComputable
      inputEncoding bitstringEncoding shiftWords :=
  ⟨shiftWordsPolytimeWitness⟩

/-- The raw output is the canonical encoding of the represented entry plus
twice the represented selected offset. -/
theorem shiftWords_eq_encode
    (vertex boundary entry : List Bool) :
    shiftWords ((vertex, boundary), entry) =
      natBitEncoding.encode
        (littleEndianValue entry +
          2 *
            littleEndianValue
              (selectedOffset
                ((vertex, boundary), entry))) := by
  rw [shiftWords, TM2BinaryAddition.sumWords,
    binarySumWords_eq_encode]
  simp [prepareWords, littleEndianValue, Nat.add_comm]

end Undec.Core.Holant.Complexity.TM2BinaryAttachmentShift
