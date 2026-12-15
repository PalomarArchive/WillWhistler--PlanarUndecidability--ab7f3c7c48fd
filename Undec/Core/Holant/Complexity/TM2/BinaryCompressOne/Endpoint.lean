module

public import Undec.Core.Holant.Complexity.TM2.BinaryCompressOne.Bounds

/-!
# Binary one-index compression: standard endpoint

This module packages the exact finite-machine run, displayed time
polynomial, and output-size theorem at Undec.Core.Holant's standard raw-word
`PolytimeComputable` interface.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryCompressOne

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- Explicit standard-machine witness for raw one-index compression. -/
noncomputable def compressOneWordsPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      (prodBitEncoding
        bitstringEncoding bitstringEncoding).encode
      bitstringEncoding.encode
      compressOneWords where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := compressionTimePolynomial
  outputsFun words := by
    rcases words with ⟨removed, index⟩
    unfold Turing.TM2OutputsInTime
    have run :=
      EvalsToInTime.mono
        (secondBound :=
          Polynomial.eval
            ((prodBitEncoding
                bitstringEncoding
                bitstringEncoding).encode
              (removed, index)).length
            compressionTimePolynomial)
        (compressOneWords_evalsInTime
          removed index)
        (by
          rw [compressionTimePolynomial_eval]
          simpa [BitEncoding.size] using
            compressionTime_le removed index)
    convert run using 1 <;> simp

/-- Arbitrary-word one-index compression reaches the standard polynomial
time endpoint. -/
theorem compressOneWords_polytime :
    PolytimeComputable
      (prodBitEncoding
        bitstringEncoding bitstringEncoding)
      bitstringEncoding
      compressOneWords :=
  ⟨compressOneWordsPolytimeWitness⟩

end Undec.Core.Holant.Complexity.TM2BinaryCompressOne
