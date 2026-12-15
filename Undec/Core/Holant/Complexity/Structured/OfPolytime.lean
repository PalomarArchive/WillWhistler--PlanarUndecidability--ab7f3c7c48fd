module

public import Undec.Core.Holant.Complexity.Structured.Definition
public import Undec.Core.Holant.Complexity.TM2.OutputSize

/-!
# Registering a polynomial-time machine as a structured program

The polynomial output-size field follows from the finite machine itself.
This lets a public TM2 witness enter the structured-program algebra without
a separate representation-growth certificate.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured.Program

/-- Package any standard polynomial-time bit-machine function as a
structured program. -/
noncomputable def ofPolytime
    {Input Output : Type}
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (function : Input → Output)
    (polytime : Complexity.PolytimeComputable
      inputEncoding outputEncoding function) :
    Program Input Output inputEncoding outputEncoding where
  run := function
  outputSize :=
    Complexity.TM2OutputSize.polytime_output_size polytime
  polytime := polytime

@[simp]
theorem ofPolytime_run
    {Input Output : Type}
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (function : Input → Output)
    (polytime : Complexity.PolytimeComputable
      inputEncoding outputEncoding function)
    (input : Input) :
    (ofPolytime inputEncoding outputEncoding
      function polytime).run input = function input :=
  rfl

end Undec.Core.Holant.Complexity.Structured.Program
