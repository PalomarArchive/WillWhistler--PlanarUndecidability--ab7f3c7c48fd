module

public import Undec.Core.Holant.Complexity.Structured.Definition
public import Undec.Core.Holant.Complexity.TM2.ProductMapSecond

/-!
# Structured retained-context application

This is the product strength needed to retain already parsed data while an
independently audited structured program transforms a second component.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

namespace Program

/-- Apply a structured program to the second component while retaining the
first component literally. -/
noncomputable def mapSecond
    {Context Input Output : Type}
    {inputEncoding : BitEncoding Input}
    {outputEncoding : BitEncoding Output}
    (program :
      Program Input Output
        inputEncoding outputEncoding)
    (contextEncoding : BitEncoding Context) :
    Program
      (Context × Input)
      (Context × Output)
      (prodBitEncoding contextEncoding inputEncoding)
      (prodBitEncoding contextEncoding outputEncoding) where
  run := TM2ProductMapSecond.mapSecond program.run
  outputSize :=
    TM2ProductMapSecond.mapSecond_polynomialOutputSize
      contextEncoding inputEncoding outputEncoding
      program.run program.outputSize
  polytime :=
    TM2ProductMapSecond.mapSecond_polytime
      program.polytime program.outputSize

@[simp]
theorem mapSecond_run
    {Context Input Output : Type}
    {inputEncoding : BitEncoding Input}
    {outputEncoding : BitEncoding Output}
    (program :
      Program Input Output
        inputEncoding outputEncoding)
    (contextEncoding : BitEncoding Context)
    (context : Context)
    (input : Input) :
    (program.mapSecond contextEncoding).run
        (context, input) =
      (context, program.run input) :=
  rfl

end Program

end Undec.Core.Holant.Complexity.Structured
