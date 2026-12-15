module

public import Undec.Core.Holant.Complexity.Structured.Definition
public import Undec.Core.Holant.Complexity.TM2.FiniteDomain

/-!
# Structured programs on fixed finite domains

This module registers the independently proved finite lookup transducer with
the proof-carrying structured interface.  The input domain is fixed and
finite; the output type and both encodings are arbitrary.

The constructor is noncomputable only because it packages finite control
tables and proof witnesses.  Its `run` field is exactly the supplied
function, and the underlying machine, exact run, and finite output bound are
audited in `Undec.Core.Holant.Complexity.TM2.FiniteDomain`.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

/-- Register a fixed finite-domain function as a proof-carrying structured
program. -/
noncomputable def ofFiniteDomain
    {Input Output : Type}
    [Fintype Input]
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (function : Input → Output) :
    Program Input Output
      inputEncoding outputEncoding where
  run := function
  outputSize :=
    TM2FiniteDomain.finiteDomain_polynomialOutputSize
      inputEncoding outputEncoding function
  polytime :=
    TM2FiniteDomain.finiteDomain_polytime
      inputEncoding outputEncoding function

@[simp]
theorem ofFiniteDomain_run
    {Input Output : Type}
    [Fintype Input]
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (function : Input → Output)
    (input : Input) :
    (ofFiniteDomain
      inputEncoding outputEncoding function).run input =
        function input :=
  rfl

end Undec.Core.Holant.Complexity.Structured
