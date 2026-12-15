module

public import Undec.Core.Holant.Complexity.BitModel
public import Undec.Core.Holant.Complexity.SizeRelation
public import Undec.Core.Holant.Complexity.TM2.WordHead
public import Undec.Core.Holant.Complexity.TM2.WordStructural
public import Undec.Core.Holant.Encoding.Natural

/-!
# First canonical binary-natural machine primitives

The canonical natural encoding is little-endian.  Consequently:

* division by two is raw-word tail;
* `2n+1` is raw-word prepending of `true`.

This module reuses the independently audited structural word machines and
proves their exact semantic meaning under `natBitEncoding`.  Comparison and
truncated subtraction are deliberately separate future primitives.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2Natural

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- Canonical Boolean parity function used by the bit machine. -/
def parity
    (value : ℕ) : Bool :=
  decide (value % 2 = 1)

/-- Exact canonical scan for the least-significant parity bit. -/
def parity_evalsInTime
    (value : ℕ) :
    StateTransition.EvalsToInTime
      TM2WordHead.machine.step
      (Turing.initList TM2WordHead.machine
        (natBitEncoding.encode value))
      (some
        (Turing.haltList TM2WordHead.machine
          (boolBitEncoding.encode
            (parity value))))
      (natBitEncoding.size value + 1) := by
  have run :=
    TM2WordHead.head_evalsInTime
      (natBitEncoding.encode value)
  have hhead :
      (Computability.encodeNat value).head?.getD
          false =
        decide (value % 2 = 1) := by
    simpa only [natBitEncoding_encode] using
      natBitEncoding_head_eq_mod_two value
  simpa only [natBitEncoding_size,
    natBitEncoding_encode,
    boolBitEncoding_encode, parity,
    TM2WordHead.headDFalse, hhead] using run

/-- Exact one-step canonical run for natural division by two. -/
def divTwo_evalsInTime
    (value : ℕ) :
    StateTransition.EvalsToInTime
      TM2WordStructural.tailMachine.step
      (Turing.initList
        TM2WordStructural.tailMachine
        (natBitEncoding.encode value))
      (some
        (Turing.haltList
          TM2WordStructural.tailMachine
          (natBitEncoding.encode (value / 2))))
      1 := by
  simpa only
    [natBitEncoding_encode_div_two] using
      TM2WordStructural.tail_evalsInTime
        (natBitEncoding.encode value)

/-- Exact one-step canonical run for `2n+1`. -/
def twoMulAddOne_evalsInTime
    (value : ℕ) :
    StateTransition.EvalsToInTime
      (TM2WordStructural.prependMachine true).step
      (Turing.initList
        (TM2WordStructural.prependMachine true)
        (natBitEncoding.encode value))
      (some
        (Turing.haltList
          (TM2WordStructural.prependMachine true)
          (natBitEncoding.encode
            (2 * value + 1))))
      1 := by
  simpa only
    [natBitEncoding_encode_two_mul_add_one] using
      TM2WordStructural.prepend_evalsInTime
        true (natBitEncoding.encode value)

/-- Explicit standard-machine witness for natural division by two. -/
noncomputable def divTwoPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      natBitEncoding.encode
      natBitEncoding.encode
      (fun value : ℕ => value / 2) where
  tm := TM2WordStructural.tailMachine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun value := by
    unfold Turing.TM2OutputsInTime
    simpa using divTwo_evalsInTime value

/-- Explicit standard-machine witness for `2n+1`. -/
noncomputable def twoMulAddOnePolytimeWitness :
    Turing.TM2ComputableInPolyTime
      natBitEncoding.encode
      natBitEncoding.encode
      (fun value : ℕ => 2 * value + 1) where
  tm := TM2WordStructural.prependMachine true
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun value := by
    unfold Turing.TM2OutputsInTime
    simpa using twoMulAddOne_evalsInTime value

/-- Explicit standard-machine witness for canonical binary parity. -/
noncomputable def parityPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      natBitEncoding.encode
      boolBitEncoding.encode
      parity where
  tm := TM2WordHead.machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + 1
  outputsFun value := by
    unfold Turing.TM2OutputsInTime
    simpa using parity_evalsInTime value

/-- Division by two cannot increase canonical binary length. -/
theorem divTwo_size_le
    (value : ℕ) :
    natBitEncoding.size (value / 2) ≤
      natBitEncoding.size value := by
  simp only [BitEncoding.size,
    natBitEncoding_encode_div_two]
  simp only [List.length_tail]
  omega

/-- `2n+1` adds exactly one least-significant bit. -/
@[simp]
theorem twoMulAddOne_size
    (value : ℕ) :
    natBitEncoding.size (2 * value + 1) =
      natBitEncoding.size value + 1 := by
  unfold BitEncoding.size
  rw [natBitEncoding_encode_two_mul_add_one]
  simp

/-- Natural division by two has polynomial output size. -/
theorem divTwo_polynomialOutputSize :
    PolynomialOutputSize
      natBitEncoding natBitEncoding
      (fun value : ℕ => value / 2) := by
  refine ⟨1, 1, ?_⟩
  intro value
  have hsize := divTwo_size_le value
  simpa using hsize.trans
    (Nat.le_add_right
      (natBitEncoding.size value) 1)

/-- `2n+1` has polynomial output size. -/
theorem twoMulAddOne_polynomialOutputSize :
    PolynomialOutputSize
      natBitEncoding natBitEncoding
      (fun value : ℕ => 2 * value + 1) := by
  refine ⟨1, 1, ?_⟩
  intro value
  change
    natBitEncoding.size (2 * value + 1) ≤
      1 * (natBitEncoding.size value + 1) ^ 1
  rw [twoMulAddOne_size]
  simp

/-- Parity has constant one-bit output size. -/
theorem parity_polynomialOutputSize :
    PolynomialOutputSize
      natBitEncoding boolBitEncoding parity := by
  refine ⟨1, 0, ?_⟩
  intro value
  simp

/-- Natural division by two reaches the standard polynomial-time endpoint. -/
theorem divTwo_polytime :
    PolytimeComputable
      natBitEncoding natBitEncoding
      (fun value : ℕ => value / 2) :=
  ⟨divTwoPolytimeWitness⟩

/-- `2n+1` reaches the standard polynomial-time endpoint. -/
theorem twoMulAddOne_polytime :
    PolytimeComputable
      natBitEncoding natBitEncoding
      (fun value : ℕ => 2 * value + 1) :=
  ⟨twoMulAddOnePolytimeWitness⟩

/-- Canonical binary parity reaches the standard polynomial-time endpoint. -/
theorem parity_polytime :
    PolytimeComputable
      natBitEncoding boolBitEncoding parity :=
  ⟨parityPolytimeWitness⟩

end Undec.Core.Holant.Complexity.TM2Natural
