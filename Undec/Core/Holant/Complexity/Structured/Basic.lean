module

public import Undec.Core.Holant.Complexity.Structured.Definition
public import Undec.Core.Holant.Complexity.TM2.Composition

/-!
# Basic structured-program combinators

Identity, size-aware sequential composition, and semantic transport for the
proof-carrying `Program` interface.  This module imports Undec.Core.Holant's standard
machine composition theorem; clients which only register an independently
proved primitive import `Structured.Definition` instead.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

namespace Program

/-- The identity structured program. -/
def identity
    {Input : Type}
    (encoding : BitEncoding Input) :
    Program Input Input encoding encoding where
  run := id
  outputSize :=
    polynomialOutputSize_id encoding
  polytime :=
    identity_polytime encoding

/-- Structured programs compose.  The first program's bundled output-size
certificate is exactly the intermediate-size premise consumed by the
standard-machine composition theorem. -/
def comp
    {Input Middle Output : Type}
    {inputEncoding : BitEncoding Input}
    {middleEncoding : BitEncoding Middle}
    {outputEncoding : BitEncoding Output}
    (second :
      Program Middle Output
        middleEncoding outputEncoding)
    (first :
      Program Input Middle
        inputEncoding middleEncoding) :
    Program Input Output
      inputEncoding outputEncoding where
  run :=
    second.run ∘ first.run
  outputSize :=
    second.outputSize.comp first.outputSize
  polytime :=
    PolytimeComputable.comp
      second.polytime first.polytime
      first.outputSize

@[simp]
theorem identity_run
    {Input : Type}
    (encoding : BitEncoding Input)
    (input : Input) :
    (identity encoding).run input = input :=
  rfl

@[simp]
theorem comp_run
    {Input Middle Output : Type}
    {inputEncoding : BitEncoding Input}
    {middleEncoding : BitEncoding Middle}
    {outputEncoding : BitEncoding Output}
    (second :
      Program Middle Output
        middleEncoding outputEncoding)
    (first :
      Program Input Middle
        inputEncoding middleEncoding)
    (input : Input) :
    (second.comp first).run input =
      second.run (first.run input) :=
  rfl

/-- Replace a program's exposed semantic function by a pointwise equal
specification without changing either machine or growth evidence. -/
def transport
    {Input Output : Type}
    {inputEncoding : BitEncoding Input}
    {outputEncoding : BitEncoding Output}
    (program :
      Program Input Output
        inputEncoding outputEncoding)
    (function : Input → Output)
    (correct :
      ∀ input, program.run input = function input) :
    Program Input Output
      inputEncoding outputEncoding where
  run := function
  outputSize := by
    have equality :
        function = program.run :=
      funext fun input => (correct input).symm
    rw [equality]
    exact program.outputSize
  polytime := by
    have equality :
        function = program.run :=
      funext fun input => (correct input).symm
    rw [equality]
    exact program.polytime

@[simp]
theorem transport_run
    {Input Output : Type}
    {inputEncoding : BitEncoding Input}
    {outputEncoding : BitEncoding Output}
    (program :
      Program Input Output
        inputEncoding outputEncoding)
    (function : Input → Output)
    (correct :
      ∀ input, program.run input = function input)
    (input : Input) :
    (program.transport function correct).run input =
      function input :=
  rfl

end Program

end Undec.Core.Holant.Complexity.Structured
