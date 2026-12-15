module

public import Undec.Core.Holant.Statement.EncodingSize
public import Undec.Core.Holant.Encoding.Basic

/-!
# Primitive encoding-size comparisons

The statement uses Mathlib's binary natural-number code, mapped into its
six-symbol alphabet. Mapping symbols does not change length, so its primitive
bit sizes agree exactly with the integrated Boolean-string model.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement

theorem encodeBits_length_eq_bitstringEncoding_size (bits : List Bool) :
    (encodeBits bits).length = bitstringEncoding.size bits := by
  simp [encodeBits_length]

theorem encodeBool_length_eq_boolBitEncoding_size (b : Bool) :
    (encodeBool b).length = boolBitEncoding.size b := by
  simp [encodeBool_length]

theorem encodeNat_length_eq_natBitEncoding_size (n : ℕ) :
    (encodeNat n).length = natBitEncoding.size n := by
  simp [encodeNat_length]

theorem encodeNat_length_eq_natSize (n : ℕ) :
    (encodeNat n).length = Nat.size n := by
  rw [encodeNat_length_eq_natBitEncoding_size,
    natBitEncoding_size_eq_natSize]

end Undec.Core.Holant.Bridge
