module

public import Undec.Core.Holant.Complexity.SizeRelation
public import Undec.Core.Holant.Encoding.Product

/-!
# Retained-context product semantics

This is the machine-independent contract for applying a certified function
to the second component of a product while retaining the first component:

```text
(context, input) ↦ (context, function input).
```

The public representation uses Undec.Core.Holant's self-delimiting product encoding.
The representation-growth theorem is stated separately from runtime so the
host cannot hide an unbounded copied context or client result.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2ProductMapSecond

variable {Context Input Output : Type*}

/-- Public retained-context input encoding. -/
abbrev inputEncoding
    (contextEncoding : BitEncoding Context)
    (inputEncoding : BitEncoding Input) :
    BitEncoding (Context × Input) :=
  prodBitEncoding contextEncoding inputEncoding

/-- Public retained-context output encoding. -/
abbrev outputEncoding
    (contextEncoding : BitEncoding Context)
    (outputEncoding : BitEncoding Output) :
    BitEncoding (Context × Output) :=
  prodBitEncoding contextEncoding outputEncoding

/-- Apply a function to the second component and retain the first. -/
def mapSecond
    (function : Input → Output)
    (value : Context × Input) :
    Context × Output :=
  (value.1, function value.2)

/-- The client input word is physically contained in the complete public
product input. -/
theorem secondSize_le_inputSize
    (contextEncoding : BitEncoding Context)
    (inputCode : BitEncoding Input)
    (context : Context)
    (input : Input) :
    inputCode.size input ≤
      (inputEncoding contextEncoding
        inputCode).size (context, input) := by
  simp only [inputEncoding, prodBitEncoding_size]
  omega

/-- The retained context word is physically contained in the complete
public product input. -/
theorem contextSize_le_inputSize
    (contextEncoding : BitEncoding Context)
    (inputCode : BitEncoding Input)
    (context : Context)
    (input : Input) :
    contextEncoding.size context ≤
      (inputEncoding contextEncoding
        inputCode).size (context, input) := by
  simp only [inputEncoding, prodBitEncoding_size]
  omega

/-- A client output-size certificate lifts to retained-context product
application. -/
theorem mapSecond_polynomialOutputSize
    (contextEncoding : BitEncoding Context)
    (inputCode : BitEncoding Input)
    (outputCode : BitEncoding Output)
    (function : Input → Output)
    (hfunction :
      PolynomialOutputSize
        inputCode outputCode function) :
    PolynomialOutputSize
      (inputEncoding contextEncoding inputCode)
      (outputEncoding contextEncoding outputCode)
      (mapSecond function) := by
  rcases hfunction with
    ⟨constant, exponent, hfunction⟩
  refine ⟨constant + 3, exponent + 1, ?_⟩
  rintro ⟨context, input⟩
  let publicSize :=
    (inputEncoding contextEncoding
      inputCode).size (context, input)
  let base := publicSize + 1
  have hbase : 1 ≤ base := by
    simp [base]
  have hcontext :
      contextEncoding.size context ≤ base := by
    exact
      (contextSize_le_inputSize
        contextEncoding inputCode
        context input).trans
        (by simp [base, publicSize])
  have hsecond :
      inputCode.size input + 1 ≤ base := by
    have hraw :=
      secondSize_le_inputSize
        contextEncoding inputCode
        context input
    change inputCode.size input ≤ publicSize at hraw
    exact Nat.add_le_add_right hraw 1
  have hresult :
      outputCode.size (function input) ≤
        constant * base ^ exponent := by
    exact
      (hfunction input).trans
        (Nat.mul_le_mul_left constant
          (Nat.pow_le_pow_left hsecond exponent))
  have hpower :
      base ^ exponent ≤
        base ^ (exponent + 1) := by
    rw [pow_succ]
    have :=
      Nat.mul_le_mul_left
        (base ^ exponent) hbase
    simpa [Nat.mul_comm] using this
  have hbasePower :
      base ≤ base ^ (exponent + 1) := by
    rw [pow_succ]
    have hone :
        1 ≤ base ^ exponent :=
      Nat.one_le_pow exponent base hbase
    have :=
      Nat.mul_le_mul_right base hone
    simpa [Nat.mul_comm] using this
  have hcontextPart :
      2 * contextEncoding.size context + 1 ≤
        3 * base ^ (exponent + 1) := by
    calc
      2 * contextEncoding.size context + 1
          ≤ 3 * base := by
        omega
      _ ≤ 3 * base ^ (exponent + 1) :=
        Nat.mul_le_mul_left 3 hbasePower
  have hresultPower :
      outputCode.size (function input) ≤
        constant * base ^ (exponent + 1) :=
    hresult.trans
      (Nat.mul_le_mul_left constant hpower)
  have hfinal :
      2 * contextEncoding.size context + 1 +
          outputCode.size (function input) ≤
        (constant + 3) * base ^ (exponent + 1) := by
    calc
      2 * contextEncoding.size context + 1 +
            outputCode.size (function input)
          ≤
        3 * base ^ (exponent + 1) +
          constant * base ^ (exponent + 1) :=
        Nat.add_le_add hcontextPart hresultPower
      _ =
        (constant + 3) *
          base ^ (exponent + 1) := by
        rw [Nat.add_mul]
        omega
  simpa [outputEncoding, inputEncoding,
    mapSecond, base, publicSize] using hfinal

end Undec.Core.Holant.Complexity.TM2ProductMapSecond
