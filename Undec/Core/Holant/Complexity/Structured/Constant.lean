module

public import Undec.Core.Holant.Complexity.EncodingTransport
public import Undec.Core.Holant.Complexity.Structured.Basic
public import Undec.Core.Holant.Complexity.Structured.Finite
public import Undec.Core.Holant.Complexity.Structured.Product
public import Undec.Core.Holant.Complexity.TM2.WordStructural

/-!
# Structured constant programs

This module constructs a constant-output program for an arbitrary input
encoding. The construction is deliberately visible:

1. prepend the empty-unit product delimiter to retain the input as the
   second component of `Unit × Input`;
2. project the unit component, discarding the input; and
3. use the finite-domain lookup client on `Unit` to emit the fixed value.

Thus constant programs require no hidden closure axiom for polynomial-time
computability.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

/-- Prefix an arbitrarily encoded input with the empty first-component frame,
thereby constructing `((), input)` literally. -/
noncomputable def attachUnit
    {Input : Type}
    (inputEncoding : BitEncoding Input) :
    Program
      Input (Unit × Input)
      inputEncoding
      (prodBitEncoding unitBitEncoding inputEncoding) where
  run := fun input => ((), input)
  outputSize :=
    Complexity.PolynomialOutputSize.transport_encoding
      inputEncoding.encode
      (fun input => ((), input))
      (fun _ => rfl)
      (fun input => by
        change
          true :: inputEncoding.encode input =
            productFirstFrame [] ++
              inputEncoding.encode input
        rfl)
      (TM2WordStructural.prepend_polynomialOutputSize true)
  polytime :=
    Complexity.PolytimeComputable.transport_encoding
      inputEncoding.encode
      (fun input => ((), input))
      (fun _ => rfl)
      (fun input => by
        change
          true :: inputEncoding.encode input =
            productFirstFrame [] ++
              inputEncoding.encode input
        rfl)
      (TM2WordStructural.prepend_polytime true)

@[simp]
theorem attachUnit_run
    {Input : Type}
    (inputEncoding : BitEncoding Input)
    (input : Input) :
    (attachUnit inputEncoding).run input =
      ((), input) :=
  rfl

/-- Emit one fixed encoded value on every input. -/
noncomputable def constant
    {Input Output : Type}
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (value : Output) :
    Program Input Output
      inputEncoding outputEncoding :=
  ((ofFiniteDomain
      unitBitEncoding outputEncoding
      (fun _ : Unit => value)).comp
    ((projectFirst unitBitEncoding inputEncoding).comp
      (attachUnit inputEncoding))).transport
        (fun _ => value)
        (fun _ => rfl)

@[simp]
theorem constant_run
    {Input Output : Type}
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (value : Output)
    (input : Input) :
    (constant inputEncoding outputEncoding value).run input =
      value :=
  rfl

end Undec.Core.Holant.Complexity.Structured
