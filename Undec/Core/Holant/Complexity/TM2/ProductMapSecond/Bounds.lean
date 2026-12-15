module

public import Undec.Core.Holant.Complexity.PolynomialBound
public import Undec.Core.Holant.Complexity.TM2.ProductMapSecond.Run

/-!
# Polynomial bounds for retained-context product application

For public input length `X`, the host is bounded by

```text
clientTime(X) + 2 outputBound(X) + 7(X+1).
```

The context word and client input are both physically bounded by `X`; the
client output is controlled by its independent representation certificate.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2ProductMapSecond

noncomputable section

variable {Context Input Output : Type}
variable {contextEncoding : BitEncoding Context}
variable {inputEncoding : BitEncoding Input}
variable {outputEncoding : BitEncoding Output}
variable {function : Input → Output}

variable (witness :
  ClientWitness inputEncoding outputEncoding function)

/-- Displayed time polynomial for the complete host. -/
noncomputable def timePolynomial
    (outputBound : Polynomial ℕ) :
    Polynomial ℕ :=
  witness.time +
    Polynomial.C 2 * outputBound +
    Polynomial.C 7 * (Polynomial.X + 1)

@[simp]
theorem timePolynomial_eval
    (outputBound : Polynomial ℕ)
    (publicSize : ℕ) :
    (timePolynomial witness outputBound).eval publicSize =
      witness.time.eval publicSize +
        2 * outputBound.eval publicSize +
        7 * (publicSize + 1) := by
  simp [timePolynomial]

/-- The client time is bounded by evaluation at the complete product
length. -/
theorem clientTime_le_inputSize
    (context : Context)
    (input : Input) :
    clientTime witness input ≤
      witness.time.eval
        ((TM2ProductMapSecond.inputEncoding
          contextEncoding inputEncoding).size
            (context, input)) := by
  have hsecond :=
    secondSize_le_inputSize
      contextEncoding inputEncoding context input
  have hmono :=
    polynomial_eval_mono witness.time hsecond
  simpa [clientTime, BitEncoding.size] using hmono

/-- A selected client-output polynomial may also be evaluated at the
complete product length. -/
theorem resultSize_le_inputSize
    (outputBound : Polynomial ℕ)
    (houtput :
      ∀ input,
        outputEncoding.size (function input) ≤
          outputBound.eval
            (inputEncoding.size input))
    (context : Context)
    (input : Input) :
    outputEncoding.size (function input) ≤
      outputBound.eval
        ((TM2ProductMapSecond.inputEncoding
          contextEncoding inputEncoding).size
            (context, input)) := by
  have hsecond :=
    secondSize_le_inputSize
      contextEncoding inputEncoding context input
  exact
    (houtput input).trans
      (polynomial_eval_mono outputBound hsecond)

/-- The exact canonical run fits the displayed public-input polynomial. -/
theorem runTime_le
    (outputBound : Polynomial ℕ)
    (houtput :
      ∀ input,
        outputEncoding.size (function input) ≤
          outputBound.eval
            (inputEncoding.size input))
    (context : Context)
    (input : Input) :
    runTime
        (contextEncoding := contextEncoding)
        witness context input ≤
      (timePolynomial witness outputBound).eval
        ((TM2ProductMapSecond.inputEncoding
          contextEncoding inputEncoding).size
            (context, input)) := by
  let publicSize :=
    (TM2ProductMapSecond.inputEncoding
      contextEncoding inputEncoding).size
        (context, input)
  have hcontext :=
    contextSize_le_inputSize
      contextEncoding inputEncoding context input
  have hsecond :=
    secondSize_le_inputSize
      contextEncoding inputEncoding context input
  have hclient :=
    clientTime_le_inputSize
      (contextEncoding := contextEncoding)
      witness context input
  have hresult :=
    resultSize_le_inputSize
      (contextEncoding := contextEncoding)
      outputBound houtput context input
  change contextEncoding.size context ≤ publicSize at hcontext
  change inputEncoding.size input ≤ publicSize at hsecond
  change
    clientTime witness input ≤
      witness.time.eval publicSize at hclient
  change
    outputEncoding.size (function input) ≤
      outputBound.eval publicSize at hresult
  dsimp only [publicSize] at hcontext hsecond hclient hresult
  rw [timePolynomial_eval]
  simp only [runTime]
  omega

end

end Undec.Core.Holant.Complexity.TM2ProductMapSecond
