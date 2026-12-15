module

public import Undec.Core.Holant.Encoding.List
public import Undec.Core.Holant.Encoding.Product

/-!
# Dimension-witnessing unary natural encoding

Binary naturals remain the ordinary compact representation.  Some dense
algorithm inputs, however, must make a declared dimension contribute at
least linearly to input length.  Otherwise a degenerate empty table can
declare exponentially many variables while occupying only logarithmically
many bits, making even the exact output length non-polynomial.

`unaryNatBitEncoding` represents `n` as a self-delimiting list of `n` unit
values.  Under the project's list format its exact size is `2 * (n + 1)`.
-/

@[expose] public section

namespace Undec.Core.Holant

/-- Encode a natural number by the length of a self-delimiting unit list. -/
def unaryNatBitEncoding : BitEncoding ℕ where
  encode value :=
    (listBitEncoding unitBitEncoding).encode
      (List.replicate value ())
  decode bits :=
    List.length <$> (listBitEncoding unitBitEncoding).decode bits
  decode_encode value := by
    simp [List.length_replicate]

/-- The unary dimension encoding has exactly two bits per list token,
including its final delimiter. -/
@[simp]
theorem unaryNatBitEncoding_size (value : ℕ) :
    unaryNatBitEncoding.size value = 2 * (value + 1) := by
  change
    (listBitEncoding unitBitEncoding).size
        (List.replicate value ()) =
      2 * (value + 1)
  rw [listBitEncoding_size]
  congr 1
  induction value with
  | zero =>
      rfl
  | succ value induction =>
      simp [List.replicate_succ, listEncodingTokenCount,
        induction]
      omega

/-- A unary-encoded dimension is bounded by its encoded bit length. -/
theorem value_le_unaryNatBitEncoding_size (value : ℕ) :
    value ≤ unaryNatBitEncoding.size value := by
  rw [unaryNatBitEncoding_size]
  omega

end Undec.Core.Holant
