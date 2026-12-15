module

public import Undec.Core.Holant.Complexity.BitModel
public import Undec.Core.Holant.Complexity.SizeRelation

/-!
# Proof-carrying structured-program interface

`Program` is the smallest stable interface above raw standard machines.  It
packages a semantic function, polynomial encoded-output growth, and an
explicit standard TM2 polynomial-time implementation.

This file contains only the record and its endpoint projection.  Identity,
composition, finite lookup registration, and word primitives live in
separate modules so clients do not inherit machines they do not use.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

/-- A semantic function together with its standard bit-machine
implementation and encoded-output growth certificate. -/
structure Program
    (Input Output : Type)
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output) where
  /-- The mathematical function computed by the program. -/
  run : Input → Output
  /-- The encoded result has polynomial length in the encoded input. -/
  outputSize :
    PolynomialOutputSize inputEncoding outputEncoding run
  /-- The function is computed by an explicit polynomial-time TM2. -/
  polytime :
    PolytimeComputable inputEncoding outputEncoding run

namespace Program

/-- Forget structure and retain the standard polynomial-time endpoint. -/
theorem toPolytimeComputable
    {Input Output : Type}
    {inputEncoding : BitEncoding Input}
    {outputEncoding : BitEncoding Output}
    (program :
      Program Input Output
        inputEncoding outputEncoding) :
    PolytimeComputable
      inputEncoding outputEncoding program.run :=
  program.polytime

end Program

end Undec.Core.Holant.Complexity.Structured
