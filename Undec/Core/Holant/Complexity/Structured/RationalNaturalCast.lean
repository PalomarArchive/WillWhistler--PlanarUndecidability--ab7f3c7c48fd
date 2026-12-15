module

public import Undec.Core.Holant.Complexity.Structured.IntegerArithmetic
public import Undec.Core.Holant.Complexity.Structured.RawRational

/-!
# Extracting a natural result from an exact rational

Interpolation recovery is rational-valued even when its correct result
is a counting number. On arbitrary response words the total converter
returns the nonnegative part of the reduced numerator. On the image of
`Nat.cast`, it returns the original natural exactly.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

/-- Truncate a canonical integer to a natural by reading its constructor
tag and payload. -/
noncomputable def integerToNatural :
    Program ℤ ℕ intBitEncoding natBitEncoding := by
  let taggedEncoding :=
    prodBitEncoding boolBitEncoding natBitEncoding
  let sign := projectFirst boolBitEncoding natBitEncoding
  let payload := projectSecond boolBitEncoding natBitEncoding
  let zero := constant taggedEncoding natBitEncoding 0
  let select := (selectByBool natBitEncoding).comp
    (sign.fanout (zero.fanout payload))
  exact (select.comp integerTagPayload).transport
    Int.toNat (by
      intro value
      cases value <;>
        simp [select, sign, payload, zero,
          integerTagPayload, TM2IntegerTag.tagPayload])

@[simp] theorem integerToNatural_run (value : ℤ) :
    integerToNatural.run value = value.toNat :=
  rfl

/-- Read the nonnegative part of a rational's reduced numerator. -/
noncomputable def rationalNumeratorToNatural :
    Program ℚ ℕ ratBitEncoding natBitEncoding :=
  (integerToNatural.comp
    ((projectFirst intBitEncoding natBitEncoding).comp
      rationalPartsProgram)).transport
        (fun value : ℚ => value.num.toNat)
        (by intro value; rfl)

@[simp] theorem rationalNumeratorToNatural_run (value : ℚ) :
    rationalNumeratorToNatural.run value = value.num.toNat :=
  rfl

theorem rationalNumeratorToNatural_natCast (value : ℕ) :
    rationalNumeratorToNatural.run (value : ℚ) = value := by
  simp

end Undec.Core.Holant.Complexity.Structured
