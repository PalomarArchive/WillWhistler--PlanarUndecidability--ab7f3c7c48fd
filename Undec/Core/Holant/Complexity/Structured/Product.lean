module

public import Undec.Core.Holant.Complexity.Structured.Definition
public import Undec.Core.Holant.Complexity.TM2.ProductProjection

/-!
# Structured product primitives

Opaque first and second projections for the project's self-delimiting
product encoding.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

/-- Structured first projection. -/
noncomputable def projectFirst
    {First Second : Type}
    (firstEncoding : BitEncoding First)
    (secondEncoding : BitEncoding Second) :
    Program (First × Second) First
      (prodBitEncoding firstEncoding secondEncoding)
      firstEncoding where
  run := Prod.fst
  outputSize :=
    TM2ProductProjection.projectFirst_polynomialOutputSize
      firstEncoding secondEncoding
  polytime :=
    TM2ProductProjection.projectFirst_polytime
      firstEncoding secondEncoding

/-- Structured second projection. -/
noncomputable def projectSecond
    {First Second : Type}
    (firstEncoding : BitEncoding First)
    (secondEncoding : BitEncoding Second) :
    Program (First × Second) Second
      (prodBitEncoding firstEncoding secondEncoding)
      secondEncoding where
  run := Prod.snd
  outputSize :=
    TM2ProductProjection.projectSecond_polynomialOutputSize
      firstEncoding secondEncoding
  polytime :=
    TM2ProductProjection.projectSecond_polytime
      firstEncoding secondEncoding

@[simp]
theorem projectFirst_run
    {First Second : Type}
    (firstEncoding : BitEncoding First)
    (secondEncoding : BitEncoding Second)
    (input : First × Second) :
    (projectFirst firstEncoding secondEncoding).run input =
      input.1 :=
  rfl

@[simp]
theorem projectSecond_run
    {First Second : Type}
    (firstEncoding : BitEncoding First)
    (secondEncoding : BitEncoding Second)
    (input : First × Second) :
    (projectSecond firstEncoding secondEncoding).run input =
      input.2 :=
  rfl

end Undec.Core.Holant.Complexity.Structured
