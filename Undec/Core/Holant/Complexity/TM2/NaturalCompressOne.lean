module

public import Undec.Core.Holant.Complexity.TM2.BinaryCompressOne

/-!
# One-index compression of canonical binary naturals

This module transports the arbitrary-word compression machine to canonical
natural inputs.  It exposes the exact inherited run, linear bit-time bound,
output-size certificate, and standard polynomial-time endpoint for the
proof-free `IndexRemoval.compressOne` operation.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2NaturalCompressOne

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- Canonical natural one-index compression. -/
def compressOne
    (values : ℕ × ℕ) : ℕ :=
  Undec.Core.Holant.Encoding.IndexRemoval.compressOne
    values.1 values.2

/-- Raw compression specialises literally to canonical natural words. -/
theorem compressOneWords_encodeNat
    (removed index : ℕ) :
    TM2BinaryCompressOne.compressOneWords
        (natBitEncoding.encode removed,
          natBitEncoding.encode index) =
      natBitEncoding.encode
        (compressOne (removed, index)) := by
  unfold TM2BinaryCompressOne.compressOneWords
    compressOne
  rw [littleEndianValue_encodeNat,
    littleEndianValue_encodeNat]

/-- Exact canonical run inherited from the arbitrary-word machine. -/
def compressOne_evalsInTime
    (removed index : ℕ) :
    StateTransition.EvalsToInTime
      TM2BinaryCompressOne.machine.step
      (Turing.initList
        TM2BinaryCompressOne.machine
        ((prodBitEncoding
            natBitEncoding natBitEncoding).encode
          (removed, index)))
      (some
        (Turing.haltList
          TM2BinaryCompressOne.machine
          (natBitEncoding.encode
            (compressOne (removed, index)))))
      (TM2BinaryCompressOne.compressionTime
        (natBitEncoding.encode removed)
        (natBitEncoding.encode index)) := by
  have run :=
    TM2BinaryCompressOne.compressOneWords_evalsInTime
      (natBitEncoding.encode removed)
      (natBitEncoding.encode index)
  simpa only [prodBitEncoding_encode,
    bitstringEncoding_encode,
    compressOneWords_encodeNat] using run

/-- The inherited exact run fits `5X+2` in canonical encoded-pair length. -/
theorem compressOne_time_le
    (removed index : ℕ) :
    TM2BinaryCompressOne.compressionTime
        (natBitEncoding.encode removed)
        (natBitEncoding.encode index) ≤
      5 *
          (prodBitEncoding
              natBitEncoding natBitEncoding).size
            (removed, index) +
        2 := by
  have bound :=
    TM2BinaryCompressOne.compressionTime_le
      (natBitEncoding.encode removed)
      (natBitEncoding.encode index)
  simpa only [BitEncoding.size,
    prodBitEncoding_encode,
    bitstringEncoding_encode] using bound

/-- Compression output is bounded by the original index's canonical
binary length. -/
theorem compressOne_size_le_index
    (removed index : ℕ) :
    natBitEncoding.size
        (compressOne (removed, index)) ≤
      natBitEncoding.size index := by
  apply natBitEncoding_size_mono
  exact
    Undec.Core.Holant.Encoding.IndexRemoval.compressOne_le
      removed index

/-- Canonical one-index compression has polynomial output size. -/
theorem compressOne_polynomialOutputSize :
    PolynomialOutputSize
      (prodBitEncoding natBitEncoding natBitEncoding)
      natBitEncoding
      compressOne := by
  refine ⟨1, 1, ?_⟩
  rintro ⟨removed, index⟩
  have bound :=
    compressOne_size_le_index removed index
  calc
    natBitEncoding.size
        (compressOne (removed, index)) ≤
        natBitEncoding.size index :=
      bound
    _ ≤
        1 *
          ((prodBitEncoding
              natBitEncoding natBitEncoding).size
                (removed, index) +
            1) ^ 1 := by
      simp
      omega

/-- Explicit standard-machine witness for canonical natural compression. -/
noncomputable def compressOnePolytimeWitness :
    Turing.TM2ComputableInPolyTime
      (prodBitEncoding
        natBitEncoding natBitEncoding).encode
      natBitEncoding.encode
      compressOne where
  tm := TM2BinaryCompressOne.machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time :=
    TM2BinaryCompressOne.compressionTimePolynomial
  outputsFun values := by
    rcases values with ⟨removed, index⟩
    unfold Turing.TM2OutputsInTime
    have run :=
      EvalsToInTime.mono
        (secondBound :=
          Polynomial.eval
            ((prodBitEncoding
                natBitEncoding natBitEncoding).encode
              (removed, index)).length
            TM2BinaryCompressOne.compressionTimePolynomial)
        (compressOne_evalsInTime removed index)
        (by
          rw [TM2BinaryCompressOne.compressionTimePolynomial_eval]
          simpa [BitEncoding.size] using
            compressOne_time_le removed index)
    convert run using 1 <;> simp

/-- Canonical natural one-index compression reaches the standard
polynomial-time endpoint. -/
theorem compressOne_polytime :
    PolytimeComputable
      (prodBitEncoding natBitEncoding natBitEncoding)
      natBitEncoding
      compressOne :=
  ⟨compressOnePolytimeWitness⟩

end Undec.Core.Holant.Complexity.TM2NaturalCompressOne
