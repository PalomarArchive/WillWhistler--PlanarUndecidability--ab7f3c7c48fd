module

public import Undec.Core.Holant.Complexity.TM2.Composition
public import Undec.Core.Holant.Complexity.TM2.IndexedRetainedWordRow.Bounds

/-!
# Standard endpoint for indexed retained-value row maps

Given a standard polynomial-time witness and an independent polynomial
output-size proof for one client

```lean
Retained × (ℕ × Entry) → Result,
```

this module constructs the reverse-emitting indexed host and composes it
with the audited generic framed-list reversal.  The public endpoint is the
order-preserving zero-based `List.mapIdx` operation proved in
`Semantics.lean`.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2IndexedRetainedWordRow

open Turing
open Undec.Core.Holant.Complexity.TM2Run

noncomputable section

variable {Retained Entry Result : Type}
variable {retainedEncoding : BitEncoding Retained}
variable {entryEncoding : BitEncoding Entry}
variable {resultEncoding : BitEncoding Result}
variable {transform :
  Retained × (ℕ × Entry) → Result}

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
                entryEncoding).size words)) :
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
        resultEncoding transform) :
    Polynomial ℕ :=
  Classical.choose
    htransform.exists_polynomial_majorant

/-- The selected client-output majorant satisfies its defining bound. -/
theorem clientOutput_le_majorant
    (htransform :
      PolynomialOutputSize
        (entryInputEncoding retainedEncoding
          entryEncoding)
        resultEncoding transform)
    (words : Retained × (ℕ × Entry)) :
    resultEncoding.size (transform words) ≤
      (clientOutputMajorant htransform).eval
        ((entryInputEncoding retainedEncoding
            entryEncoding).size words) :=
  Classical.choose_spec
    htransform.exists_polynomial_majorant words

/-- Reverse-emitting witness selected from the supplied representation
certificate. -/
noncomputable def reverseMapWordsPolytimeWitness
    (witness :
      EntryWitness retainedEncoding entryEncoding
        resultEncoding transform)
    (htransform :
      PolynomialOutputSize
        (entryInputEncoding retainedEncoding
          entryEncoding)
        resultEncoding transform) :
    Turing.TM2ComputableInPolyTime
      (inputEncoding retainedEncoding
        entryEncoding).encode
      (outputEncoding resultEncoding).encode
      (reverseMapWords transform) :=
  reverseMapWordsPolytimeWitnessWithBound
    witness
    (clientOutputMajorant htransform)
    (clientOutput_le_majorant htransform)

/-- The reverse-emitting indexed row phase reaches a standard endpoint. -/
theorem reverseMapWords_polytime
    (witness :
      EntryWitness retainedEncoding entryEncoding
        resultEncoding transform)
    (htransform :
      PolynomialOutputSize
        (entryInputEncoding retainedEncoding
          entryEncoding)
        resultEncoding transform) :
    PolytimeComputable
      (inputEncoding retainedEncoding entryEncoding)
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
        resultEncoding transform) :
    Polynomial ℕ :=
  Classical.choose
    (reverseMapWords_polynomialOutputSize
      htransform).exists_polynomial_majorant

/-- The selected intermediate-size polynomial bounds the first phase. -/
theorem reverseOutput_le_majorant
    (htransform :
      PolynomialOutputSize
        (entryInputEncoding retainedEncoding
          entryEncoding)
        resultEncoding transform)
    (words : Retained × List Entry) :
    (outputEncoding resultEncoding).size
        (reverseMapWords transform words) ≤
      (reverseOutputMajorant htransform).eval
        ((inputEncoding retainedEncoding
            entryEncoding).size words) :=
  Classical.choose_spec
    (reverseMapWords_polynomialOutputSize
      htransform).exists_polynomial_majorant words

/-- Explicit composed witness for the intended order-preserving map. -/
noncomputable def mapWordsPolytimeWitness
    (witness :
      EntryWitness retainedEncoding entryEncoding
        resultEncoding transform)
    (htransform :
      PolynomialOutputSize
        (entryInputEncoding retainedEncoding
          entryEncoding)
        resultEncoding transform) :
    Turing.TM2ComputableInPolyTime
      (inputEncoding retainedEncoding
        entryEncoding).encode
      (outputEncoding resultEncoding).encode
      (mapWords transform) := by
  let composed :=
    TM2Composition.composeWitness
      (inputEncoding retainedEncoding entryEncoding).encode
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

/-- Generic zero-based indexed retained-value row mapping is
polynomial-time on an explicit standard composed machine. -/
theorem mapWords_polytime
    (witness :
      EntryWitness retainedEncoding entryEncoding
        resultEncoding transform)
    (htransform :
      PolynomialOutputSize
        (entryInputEncoding retainedEncoding
          entryEncoding)
        resultEncoding transform) :
    PolytimeComputable
      (inputEncoding retainedEncoding entryEncoding)
      (outputEncoding resultEncoding)
      (mapWords transform) :=
  ⟨mapWordsPolytimeWitness witness htransform⟩

end

end Undec.Core.Holant.Complexity.TM2IndexedRetainedWordRow
