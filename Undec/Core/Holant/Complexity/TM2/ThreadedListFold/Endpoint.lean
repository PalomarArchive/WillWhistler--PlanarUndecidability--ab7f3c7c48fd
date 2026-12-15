module

public import Undec.Core.Holant.Complexity.TM2.ThreadedListFold.Bounds

/-!
# Standard endpoint for threaded framed-list folds

Given one explicit standard polynomial-time client and one polynomial bound
on every prefix state, this module constructs a finite standard TM2 witness
for the complete state-threading fold.  The prefix invariant is essential:
without it, repeated polynomial-time clients could grow their intermediate
words exponentially.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2ThreadedListFold

open Turing
open Undec.Core.Holant.Complexity.TM2Run

noncomputable section

variable {State Entry : Type}
variable {stateEncoding : BitEncoding State}
variable {entryEncoding : BitEncoding Entry}
variable {step : State × Entry → State}

/-- Explicit finite standard-machine witness for the complete fold. -/
noncomputable def foldWordsPolytimeWitness
    (witness :
      StepWitness stateEncoding entryEncoding step)
    (stateBound : Polynomial ℕ)
    (hstate :
      IntermediateStateSizeBound
        stateEncoding entryEncoding step stateBound) :
    Turing.TM2ComputableInPolyTime
      (inputEncoding stateEncoding
        entryEncoding).encode
      stateEncoding.encode
      (foldWords step) where
  tm := machine witness
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := foldTimePolynomial witness stateBound
  outputsFun words := by
    rcases words with ⟨initial, entries⟩
    unfold Turing.TM2OutputsInTime
    have run :=
      EvalsToInTime.mono
        (secondBound :=
          (foldTimePolynomial
            witness stateBound).eval
              ((inputEncoding stateEncoding
                entryEncoding).encode
                (initial, entries)).length)
        (foldWords_evalsInTime
          witness initial entries)
        (by
          simpa [BitEncoding.size] using
            foldRunTime_le witness
              stateBound hstate initial entries)
    convert run using 1 <;> simp

/-- A state-threading fold with polynomially bounded prefix states is
polynomial-time on an explicit standard bit machine. -/
theorem foldWords_polytime
    (witness :
      StepWitness stateEncoding entryEncoding step)
    (stateBound : Polynomial ℕ)
    (hstate :
      IntermediateStateSizeBound
        stateEncoding entryEncoding step stateBound) :
    PolytimeComputable
      (inputEncoding stateEncoding entryEncoding)
      stateEncoding
      (foldWords step) :=
  ⟨foldWordsPolytimeWitness
    witness stateBound hstate⟩

/-- Monomial prefix envelopes supply both the standard runtime endpoint and
the independent representation-size certificate used by later
compositions. -/
theorem foldWords_polytime_and_outputSize
    (witness :
      StepWitness stateEncoding entryEncoding step)
    (constant exponent : ℕ)
    (hstate :
      IntermediateStateSizeBound
        stateEncoding entryEncoding step
        (Undec.Core.Holant.Complexity.monomialMajorant
          constant exponent)) :
    PolytimeComputable
        (inputEncoding stateEncoding entryEncoding)
        stateEncoding
        (foldWords step) ∧
      PolynomialOutputSize
        (inputEncoding stateEncoding entryEncoding)
        stateEncoding
        (foldWords step) :=
  ⟨foldWords_polytime witness
      (Undec.Core.Holant.Complexity.monomialMajorant
        constant exponent)
      hstate,
    foldWords_polynomialOutputSize
      stateEncoding entryEncoding step
      constant exponent hstate⟩

end

end Undec.Core.Holant.Complexity.TM2ThreadedListFold
