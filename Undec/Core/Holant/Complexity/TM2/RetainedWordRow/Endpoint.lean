module

public import Undec.Core.Holant.Complexity.TM2.Composition
public import Undec.Core.Holant.Complexity.TM2.RetainedWordRow.Bounds

/-!
# Standard endpoint for generic retained-value row maps

Given:

* an explicit standard polynomial-time TM2 witness for one retained-value
  and raw-word client operation; and
* an independent polynomial output-size proof for that operation,

this module constructs:

1. a finite standard machine for the reverse-emitting retained-row phase;
2. a finite standard composed machine which restores row order; and
3. public `PolytimeComputable` and `PolynomialOutputSize` certificates for
   the intended pointwise map.

The output-size hypothesis is essential: it bounds both result framing and
the intermediate word passed to the final reversal machine.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2RetainedWordRow

open Turing
open Undec.Core.Holant.Complexity.TM2Run

noncomputable section

variable {Retained Entry Result : Type}
variable {retainedEncoding : BitEncoding Retained}
variable {entryEncoding : BitEncoding Entry}
variable {resultEncoding : BitEncoding Result}
variable {transform :
  Retained × Entry → Result}

/-- Standard witness for the reverse-emitting phase under an explicit
client-output polynomial. -/
noncomputable def reverseMapWordsPolytimeWitnessWithBound
    (witness :
      EntryWitness retainedEncoding entryEncoding
        resultEncoding transform)
    (outputBound : Polynomial ℕ)
    (houtput :
      ∀ words,
        resultEncoding.size
            (transform words) ≤
          outputBound.eval
            ((entryInputEncoding retainedEncoding
                entryEncoding).size
              words)) :
    Turing.TM2ComputableInPolyTime
      (inputEncoding retainedEncoding
        entryEncoding).encode
      (outputEncoding resultEncoding).encode
      (reverseMapWords transform) where
  tm := machine witness
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := reverseTimePolynomial witness outputBound
  outputsFun words := by
    rcases words with ⟨retained, entries⟩
    unfold Turing.TM2OutputsInTime
    have run :=
      EvalsToInTime.mono
        (secondBound :=
          (reverseTimePolynomial
            witness outputBound).eval
              ((inputEncoding retainedEncoding
                  entryEncoding).encode
                (retained, entries)).length)
        (reverseMapWords_evalsInTime
          witness retained entries)
        (by
          simpa [BitEncoding.size] using
            reverseRowTime_le witness
              outputBound houtput retained entries)
    convert run using 1 <;> simp

/-- Select a concrete polynomial majorant from the client's independent
representation-size certificate. -/
noncomputable def clientOutputMajorant
    (htransform :
      PolynomialOutputSize
        (entryInputEncoding retainedEncoding
          entryEncoding)
        resultEncoding
        transform) :
    Polynomial ℕ :=
  Classical.choose
    htransform.exists_polynomial_majorant

/-- The selected client-output majorant satisfies its defining bound. -/
theorem clientOutput_le_majorant
    (htransform :
      PolynomialOutputSize
        (entryInputEncoding retainedEncoding
          entryEncoding)
        resultEncoding
        transform)
    (words : Retained × Entry) :
    resultEncoding.size (transform words) ≤
      (clientOutputMajorant htransform).eval
        ((entryInputEncoding retainedEncoding
            entryEncoding).size
          words) :=
  Classical.choose_spec
    htransform.exists_polynomial_majorant words

/-- Standard witness for the reverse-emitting phase, selecting the required
output polynomial from the supplied representation certificate. -/
noncomputable def reverseMapWordsPolytimeWitness
    (witness :
      EntryWitness retainedEncoding entryEncoding
        resultEncoding transform)
    (htransform :
      PolynomialOutputSize
        (entryInputEncoding retainedEncoding
          entryEncoding)
        resultEncoding
        transform) :
    Turing.TM2ComputableInPolyTime
      (inputEncoding retainedEncoding
        entryEncoding).encode
      (outputEncoding resultEncoding).encode
      (reverseMapWords transform) :=
  reverseMapWordsPolytimeWitnessWithBound
    witness
    (clientOutputMajorant htransform)
    (clientOutput_le_majorant htransform)

/-- The reverse-emitting retained-row phase reaches the standard endpoint. -/
theorem reverseMapWords_polytime
    (witness :
      EntryWitness retainedEncoding entryEncoding
        resultEncoding transform)
    (htransform :
      PolynomialOutputSize
        (entryInputEncoding retainedEncoding
          entryEncoding)
        resultEncoding
        transform) :
    PolytimeComputable
      (inputEncoding retainedEncoding
        entryEncoding)
      (outputEncoding resultEncoding)
      (reverseMapWords transform) :=
  ⟨reverseMapWordsPolytimeWitness
    witness htransform⟩

/-- Select a concrete intermediate-size polynomial for the complete
reverse-emitting row. -/
noncomputable def reverseOutputMajorant
    (htransform :
      PolynomialOutputSize
        (entryInputEncoding retainedEncoding
          entryEncoding)
        resultEncoding
        transform) :
    Polynomial ℕ :=
  Classical.choose
    (reverseMapWords_polynomialOutputSize
      htransform).exists_polynomial_majorant

/-- The selected intermediate-size polynomial bounds the complete first
phase. -/
theorem reverseOutput_le_majorant
    (htransform :
      PolynomialOutputSize
        (entryInputEncoding retainedEncoding
          entryEncoding)
        resultEncoding
        transform)
    (words : Retained × List Entry) :
    (outputEncoding resultEncoding).size
        (reverseMapWords transform words) ≤
      (reverseOutputMajorant htransform).eval
        ((inputEncoding retainedEncoding
            entryEncoding).size
          words) :=
  Classical.choose_spec
    (reverseMapWords_polynomialOutputSize
      htransform).exists_polynomial_majorant words

/-- Explicit composed witness for the intended order-preserving row map. -/
noncomputable def mapWordsPolytimeWitness
    (witness :
      EntryWitness retainedEncoding entryEncoding
        resultEncoding transform)
    (htransform :
      PolynomialOutputSize
        (entryInputEncoding retainedEncoding
          entryEncoding)
        resultEncoding
        transform) :
    Turing.TM2ComputableInPolyTime
      (inputEncoding retainedEncoding
        entryEncoding).encode
      (outputEncoding resultEncoding).encode
      (mapWords transform) := by
  let composed :=
    TM2Composition.composeWitness
      (inputEncoding retainedEncoding
        entryEncoding).encode
      (outputEncoding resultEncoding).encode
      (outputEncoding resultEncoding).encode
      (reverseMapWords transform)
      List.reverse
      (reverseMapWordsPolytimeWitness
        witness htransform)
      (TM2FramedList.reversePolytimeWitness
        resultEncoding)
      (reverseOutputMajorant htransform)
      (reverseOutput_le_majorant htransform)
  simpa [Function.comp_def, reverseMapWords] using
    composed

/-- Generic retained-value pointwise row mapping is polynomial-time on an
explicit standard composed machine. -/
theorem mapWords_polytime
    (witness :
      EntryWitness retainedEncoding entryEncoding
        resultEncoding transform)
    (htransform :
      PolynomialOutputSize
        (entryInputEncoding retainedEncoding
          entryEncoding)
        resultEncoding
        transform) :
    PolytimeComputable
      (inputEncoding retainedEncoding
        entryEncoding)
      (outputEncoding resultEncoding)
      (mapWords transform) :=
  ⟨mapWordsPolytimeWitness witness htransform⟩

end

end Undec.Core.Holant.Complexity.TM2RetainedWordRow
