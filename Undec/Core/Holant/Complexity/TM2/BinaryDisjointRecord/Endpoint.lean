module

public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.Bounds

/-!
# Standard polynomial-time endpoint for raw-word disjoint union

The finite machine, exact semantic run, and polynomial bit bound are
packaged here into mathlib's standard multi-stack Turing-machine endpoint.
This file introduces no transition and no new asymptotic inequality.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord

open Turing
open Undec.Core.Holant.Complexity.TM2Run

noncomputable section

/-- Concrete standard-machine witness for raw-word record disjoint union. -/
noncomputable def disjointUnionWordsPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      inputEncoding.encode
      TM2BinaryShapeRecord.RecordWords.bitEncoding.encode
      RecordWords.disjointUnion where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := timePolynomial
  outputsFun records := by
    rcases records with ⟨first, second⟩
    unfold Turing.TM2OutputsInTime
    have timeBound :
        runTime first second ≤
          timePolynomial.eval
            (inputEncoding.encode
              (first, second)).length := by
      simpa only [BitEncoding.size] using
        runTime_le first second
    have widened :=
      EvalsToInTime.mono
        (disjointUnionWords_evalsInTime
          first second)
        timeBound
    simpa using widened

/-- Raw-word record disjoint union is polynomial-time in the genuine
encoded pair length, unconditionally on semantic well-formedness. -/
theorem disjointUnionWords_polytime :
    PolytimeComputable
      inputEncoding
      TM2BinaryShapeRecord.RecordWords.bitEncoding
      RecordWords.disjointUnion :=
  ⟨disjointUnionWordsPolytimeWitness⟩

end

end Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord
