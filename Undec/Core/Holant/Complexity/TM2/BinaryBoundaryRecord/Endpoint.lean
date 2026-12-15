module

public import Undec.Core.Holant.Complexity.TM2.BinaryBoundaryRecord.Bounds

/-!
# Standard polynomial-time endpoint for raw boundary reversal

The finite machine, exact semantic run, and bit-complexity inequality are
packaged here into mathlib's standard multi-stack Turing-machine endpoint.
This small file is the public audit surface: it introduces no transition
and no new asymptotic argument.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryBoundaryRecord

open Turing
open Undec.Core.Holant.Complexity.TM2Run

noncomputable section

/-- Raw boundary reversal has polynomial encoded-output growth. -/
theorem reverseBoundary_polynomialOutputSize :
    PolynomialOutputSize
      RecordWords.bitEncoding
      RecordWords.bitEncoding
      RecordWords.reverseBoundary := by
  refine ⟨14, 2, ?_⟩
  exact reverseBoundary_size_le

/-- Concrete standard-machine witness for raw boundary reversal. -/
noncomputable def reverseBoundaryPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      RecordWords.bitEncoding.encode
      RecordWords.bitEncoding.encode
      RecordWords.reverseBoundary where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := timePolynomial
  outputsFun record := by
    unfold Turing.TM2OutputsInTime
    have timeBound :
        recordTime record ≤
          timePolynomial.eval
            (RecordWords.bitEncoding.encode record).length := by
      simpa only [BitEncoding.size] using
        recordTime_le record
    have widened :=
      EvalsToInTime.mono
        (reverseBoundary_evalsInTime record)
        timeBound
    simpa using widened

/-- Raw boundary reversal reaches Undec.Core.Holant's exact-function polynomial-time
bit-machine endpoint. -/
theorem reverseBoundary_polytime :
    PolytimeComputable
      RecordWords.bitEncoding
      RecordWords.bitEncoding
      RecordWords.reverseBoundary :=
  ⟨reverseBoundaryPolytimeWitness⟩

end

end Undec.Core.Holant.Complexity.TM2BinaryBoundaryRecord
