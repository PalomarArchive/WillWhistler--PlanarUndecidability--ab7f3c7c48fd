module

public import Undec.Core.Holant.Complexity.TM2.ProductMapSecond.Bounds

/-!
# Standard endpoint for retained-context product application

This file packages the generic host at Undec.Core.Holant's standard exact-function
endpoint.  The client supplies both its explicit polynomial-time witness
and its independent output-size certificate.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2ProductMapSecond

open Turing
open Undec.Core.Holant.Complexity.TM2Run

noncomputable section

variable {Context Input Output : Type}
variable {contextEncoding : BitEncoding Context}
variable {inputEncoding : BitEncoding Input}
variable {outputEncoding : BitEncoding Output}
variable {function : Input → Output}

/-- Select a concrete polynomial majorant from the client's output-size
certificate. -/
noncomputable def clientOutputMajorant
    (hfunction :
      PolynomialOutputSize
        inputEncoding outputEncoding function) :
    Polynomial ℕ :=
  Classical.choose
    hfunction.exists_polynomial_majorant

/-- The selected majorant has its defining pointwise property. -/
theorem clientOutput_le_majorant
    (hfunction :
      PolynomialOutputSize
        inputEncoding outputEncoding function)
    (input : Input) :
    outputEncoding.size (function input) ≤
      (clientOutputMajorant hfunction).eval
        (inputEncoding.size input) :=
  Classical.choose_spec
    hfunction.exists_polynomial_majorant input

/-- Explicit standard host witness under a supplied client-output
polynomial. -/
noncomputable def mapSecondPolytimeWitnessWithBound
    (witness :
      ClientWitness inputEncoding outputEncoding function)
    (outputBound : Polynomial ℕ)
    (houtput :
      ∀ input,
        outputEncoding.size (function input) ≤
          outputBound.eval
            (inputEncoding.size input)) :
    Turing.TM2ComputableInPolyTime
      (TM2ProductMapSecond.inputEncoding
        contextEncoding inputEncoding).encode
      (TM2ProductMapSecond.outputEncoding
        contextEncoding outputEncoding).encode
      (mapSecond function) where
  tm := machine witness
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := timePolynomial witness outputBound
  outputsFun value := by
    rcases value with ⟨context, input⟩
    unfold Turing.TM2OutputsInTime
    have run :=
      EvalsToInTime.mono
        (secondBound :=
          (timePolynomial witness outputBound).eval
            ((TM2ProductMapSecond.inputEncoding
              contextEncoding inputEncoding).encode
                (context, input)).length)
        (mapSecond_evalsInTime witness context input)
        (runTime_le witness outputBound houtput context input)
    convert run using 1 <;> simp

/-- Explicit host witness, selecting its output majorant from the client
certificate. -/
noncomputable def mapSecondPolytimeWitness
    (witness :
      ClientWitness inputEncoding outputEncoding function)
    (hfunction :
      PolynomialOutputSize
        inputEncoding outputEncoding function) :
    Turing.TM2ComputableInPolyTime
      (TM2ProductMapSecond.inputEncoding
        contextEncoding inputEncoding).encode
      (TM2ProductMapSecond.outputEncoding
        contextEncoding outputEncoding).encode
      (mapSecond function) :=
  mapSecondPolytimeWitnessWithBound
    witness
    (clientOutputMajorant hfunction)
    (clientOutput_le_majorant hfunction)

/-- Retained-context application from one concrete client witness. -/
theorem mapSecond_polytime_of_witness
    (witness :
      ClientWitness inputEncoding outputEncoding function)
    (hfunction :
      PolynomialOutputSize
        inputEncoding outputEncoding function) :
    PolytimeComputable
      (TM2ProductMapSecond.inputEncoding
        contextEncoding inputEncoding)
      (TM2ProductMapSecond.outputEncoding
        contextEncoding outputEncoding)
      (mapSecond function) :=
  ⟨mapSecondPolytimeWitness witness hfunction⟩

/-- Public retained-context closure of exact polynomial-time
computability. -/
theorem mapSecond_polytime
    (hpolytime :
      PolytimeComputable
        inputEncoding outputEncoding function)
    (hfunction :
      PolynomialOutputSize
        inputEncoding outputEncoding function) :
    PolytimeComputable
      (TM2ProductMapSecond.inputEncoding
        contextEncoding inputEncoding)
      (TM2ProductMapSecond.outputEncoding
        contextEncoding outputEncoding)
      (mapSecond function) :=
  mapSecond_polytime_of_witness
    (Classical.choice hpolytime) hfunction

end

end Undec.Core.Holant.Complexity.TM2ProductMapSecond
