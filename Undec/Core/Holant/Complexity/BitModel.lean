module

public import Undec.Core.Holant.Encoding.Basic
public import Mathlib.Computability.TuringMachine.Computable

/-!
# Standard bit-machine endpoint

Polynomial-time claims use mathlib's explicit multi-stack Turing-machine
model and project-owned Boolean-string encodings. `PolytimeComputable` is the
exact-function endpoint (FP-style); `InP` asks for a Boolean decider with an
encoded polynomial-time machine and a semantic correctness proof.

These definitions intentionally do not identify algebraic operation count
with bit complexity. Later evaluator theorems must reach this surface after
proving representation-height and primitive bit-cost bounds.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity

/-- An exact function has a polynomial-time bit implementation when an
explicit standard TM2 witness computes it under the selected encodings. -/
def PolytimeComputable {Input Output : Type}
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (function : Input → Output) : Prop :=
  Nonempty
    (Turing.TM2ComputableInPolyTime inputEncoding.encode
      outputEncoding.encode function)

/-- Alias emphasising the conventional function-class reading. -/
abbrev InFP {Input Output : Type}
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (function : Input → Output) : Prop :=
  PolytimeComputable inputEncoding outputEncoding function

/-- A predicate is in P under an explicit input encoding when a Boolean
decider is correct and has a standard polynomial-time bit implementation. -/
def InP {Input : Type} (inputEncoding : BitEncoding Input)
    (predicate : Input → Prop) : Prop :=
  ∃ decide : Input → Bool,
    (∀ input, decide input = true ↔ predicate input) ∧
      PolytimeComputable inputEncoding
        boolBitEncoding decide

/-- The identity function is polynomial-time under every finite-alphabet
encoding. -/
theorem identity_polytime {Input : Type}
    (inputEncoding : BitEncoding Input) :
    PolytimeComputable inputEncoding inputEncoding id :=
  ⟨Turing.idComputableInPolyTime inputEncoding.encode⟩

end Undec.Core.Holant.Complexity
