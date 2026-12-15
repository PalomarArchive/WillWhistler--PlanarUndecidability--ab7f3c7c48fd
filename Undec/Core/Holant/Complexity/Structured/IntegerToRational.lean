module

public import Undec.Core.Holant.Complexity.Structured.RationalNormalization
public import Undec.Core.Holant.Complexity.Structured.Constant
public import Mathlib.Data.Rat.Lemmas

/-!
# Exact integer inclusion in the canonical rational encoding

The binary signed integer is paired with the fixed denominator one.
The existing normalization machine emits the canonical rational code.
This gives a standard TM2 polynomial-time bridge from signed Gaussian
integer coordinates to the fixed number-field rational-coordinate
encoding.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

noncomputable def integerToRational :
    Program ℤ ℚ intBitEncoding ratBitEncoding := by
  let numerator := Program.identity intBitEncoding
  let denominator :=
    constant intBitEncoding natBitEncoding 1
  exact (rationalNormalize.comp
    (numerator.fanout denominator)).transport
      (fun value : ℤ => (value : ℚ))
      (by intro value; simp [numerator,
        denominator, Rat.mkRat_one])

@[simp] theorem integerToRational_run
    (value : ℤ) :
    integerToRational.run value = (value : ℚ) := rfl

theorem integerToRational_polytime :
    PolytimeComputable intBitEncoding
      ratBitEncoding (fun value : ℤ => (value : ℚ)) :=
  integerToRational.polytime

end Undec.Core.Holant.Complexity.Structured
