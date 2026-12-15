module

public import Undec.Core.Holant.Encoding.Integer
public import Undec.Core.Holant.Encoding.Product
public import Mathlib.Data.Rat.Defs

/-!
# Canonical rational bit encoding

A rational is encoded by its already-normalised integer numerator and
positive natural denominator.  Decoding normalises an arbitrary nonzero
denominator pair, while encoding always emits the unique reduced pair.
-/

@[expose] public section

namespace Undec.Core.Holant

/-- Canonical numerator/denominator encoding of rational numbers. -/
def ratBitEncoding : BitEncoding ℚ where
  encode value :=
    (prodBitEncoding intBitEncoding natBitEncoding).encode
      (value.num, value.den)
  decode bits := do
    let (numerator, denominator) ←
      (prodBitEncoding intBitEncoding natBitEncoding).decode bits
    if hdenominator : denominator = 0 then none
    else some (Rat.normalize numerator denominator hdenominator)
  decode_encode value := by
    rw [Computability.Encoding.decode_encode]
    simp [value.den_nz, Rat.normalize_self]

@[simp]
theorem ratBitEncoding_size (value : ℚ) :
    ratBitEncoding.size value =
      2 * intBitEncoding.size value.num + 1 +
        natBitEncoding.size value.den := by
  exact
    prodBitEncoding_size intBitEncoding natBitEncoding
      (value.num, value.den)

end Undec.Core.Holant
