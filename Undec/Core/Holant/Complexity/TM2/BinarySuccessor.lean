module

public import Undec.Core.Holant.Encoding.Natural

/-!
# Literal little-endian binary successor

This module isolates the representation-independent word operation used by
finite TM2 counter kernels.  `successorBits` acts on an arbitrary physical
little-endian Boolean word.  Its canonical bridge proves that the operation
is ordinary natural-number successor on `natBitEncoding`.

The operation is kept separate from every client machine so audits of a
counter kernel need not import an unrelated framed-list algorithm.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinarySuccessor

/-- Literal little-endian successor before any representation theorem is
used. -/
def successorBits : List Bool → List Bool
  | [] => [true]
  | false :: bits => true :: bits
  | true :: bits => false :: successorBits bits

@[simp]
theorem successorBits_nil :
    successorBits [] = [true] :=
  rfl

@[simp]
theorem successorBits_false
    (bits : List Bool) :
    successorBits (false :: bits) =
      true :: bits :=
  rfl

@[simp]
theorem successorBits_true
    (bits : List Bool) :
    successorBits (true :: bits) =
      false :: successorBits bits :=
  rfl

/-- Literal successor agrees with canonical binary natural successor. -/
theorem successorBits_encodeNat
    (value : ℕ) :
    successorBits (natBitEncoding.encode value) =
      natBitEncoding.encode (value + 1) := by
  rw [natBitEncoding_encode_eq_bits,
    natBitEncoding_encode_eq_bits]
  induction value using Nat.binaryRec' with
  | zero =>
      rfl
  | bit bit value canonical induction =>
      rw [Nat.bits_append_bit value bit canonical]
      cases bit with
      | false =>
          have hvalue : value ≠ 0 := by
            intro hzero
            have impossible := canonical hzero
            contradiction
          simp only [successorBits_false,
            Nat.bit_val, Bool.toNat_false,
            Nat.add_zero]
          rw [show
              2 * value + 1 =
                Nat.bit true value by
                simp [Nat.bit_val]]
          exact
            (Nat.bits_append_bit value true
              (fun _ => rfl)).symm
      | true =>
          simp only [successorBits_true,
            induction, Nat.bit_val,
            Bool.toNat_true]
          rw [show
              2 * value + 1 + 1 =
                2 * (value + 1) by omega,
            Nat.bit0_bits (value + 1)
              (by omega)]

end Undec.Core.Holant.Complexity.TM2BinarySuccessor
