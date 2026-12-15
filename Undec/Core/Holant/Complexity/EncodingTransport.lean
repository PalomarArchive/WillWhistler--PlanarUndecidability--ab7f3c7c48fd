module

public import Undec.Core.Holant.Complexity.BitModel
public import Undec.Core.Holant.Complexity.SizeRelation

/-!
# Transport across identical bit representations

A representation-level machine is often proved once on raw words and then
reused for a canonical semantic type whose encoder produces literally the
same bits.  This module records that argument once for both polynomial
output-size certificates and standard TM2 polynomial-time witnesses.

The hypotheses are exact encoding equalities, not asymptotic simulations.
Consequently the transported witness uses the same finite machine and the
same time polynomial.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity

/-- Reinterpret an explicit standard-machine witness across semantic input
and output types whose relevant encoded words are identical. -/
def transportPolytimeWitness
    {RawInput RawOutput Input Output : Type}
    {rawInputEncoding : BitEncoding RawInput}
    {rawOutputEncoding : BitEncoding RawOutput}
    {inputEncoding : BitEncoding Input}
    {outputEncoding : BitEncoding Output}
    {rawFunction : RawInput → RawOutput}
    (inputMap : Input → RawInput)
    (function : Input → Output)
    (input_encode :
      ∀ input,
        rawInputEncoding.encode (inputMap input) =
          inputEncoding.encode input)
    (output_encode :
      ∀ input,
        rawOutputEncoding.encode
            (rawFunction (inputMap input)) =
          outputEncoding.encode (function input))
    (witness :
      Turing.TM2ComputableInPolyTime
        rawInputEncoding.encode
        rawOutputEncoding.encode
        rawFunction) :
    Turing.TM2ComputableInPolyTime
      inputEncoding.encode
      outputEncoding.encode
      function where
  tm := witness.tm
  inputAlphabet := witness.inputAlphabet
  outputAlphabet := witness.outputAlphabet
  time := witness.time
  outputsFun input := by
    simpa only [input_encode input,
      output_encode input] using
      witness.outputsFun (inputMap input)

/-- Polynomial-time computability transports across exact input and output
representation equalities. -/
theorem PolytimeComputable.transport_encoding
    {RawInput RawOutput Input Output : Type}
    {rawInputEncoding : BitEncoding RawInput}
    {rawOutputEncoding : BitEncoding RawOutput}
    {inputEncoding : BitEncoding Input}
    {outputEncoding : BitEncoding Output}
    {rawFunction : RawInput → RawOutput}
    (inputMap : Input → RawInput)
    (function : Input → Output)
    (input_encode :
      ∀ input,
        rawInputEncoding.encode (inputMap input) =
          inputEncoding.encode input)
    (output_encode :
      ∀ input,
        rawOutputEncoding.encode
            (rawFunction (inputMap input)) =
          outputEncoding.encode (function input))
    (raw :
      PolytimeComputable
        rawInputEncoding rawOutputEncoding
        rawFunction) :
    PolytimeComputable
      inputEncoding outputEncoding function := by
  rcases raw with ⟨witness⟩
  exact
    ⟨transportPolytimeWitness
      inputMap function input_encode output_encode
      witness⟩

/-- Polynomial output size transports across the same exact representation
equalities. -/
theorem PolynomialOutputSize.transport_encoding
    {RawInput RawOutput Input Output : Type}
    {rawInputEncoding : BitEncoding RawInput}
    {rawOutputEncoding : BitEncoding RawOutput}
    {inputEncoding : BitEncoding Input}
    {outputEncoding : BitEncoding Output}
    {rawFunction : RawInput → RawOutput}
    (inputMap : Input → RawInput)
    (function : Input → Output)
    (input_encode :
      ∀ input,
        rawInputEncoding.encode (inputMap input) =
          inputEncoding.encode input)
    (output_encode :
      ∀ input,
        rawOutputEncoding.encode
            (rawFunction (inputMap input)) =
          outputEncoding.encode (function input))
    (raw :
      PolynomialOutputSize
        rawInputEncoding rawOutputEncoding
        rawFunction) :
    PolynomialOutputSize
      inputEncoding outputEncoding function := by
  rcases raw with ⟨constant, exponent, bound⟩
  refine ⟨constant, exponent, ?_⟩
  intro input
  have rawBound := bound (inputMap input)
  simpa only [BitEncoding.size,
    input_encode input,
    output_encode input] using rawBound

end Undec.Core.Holant.Complexity
