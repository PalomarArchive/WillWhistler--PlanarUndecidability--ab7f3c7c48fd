module

public import Undec.Core.Holant.Complexity.TM2.BinaryAddition

/-!
# Addition of canonical binary naturals

This module specialises the audited raw little-endian addition machine to
canonical natural-number words.  A Boolean parameter fixes the incoming
carry, so the two public specialisations compute `a + b` and `a + b + 1`.

The exact machine run, linear time bound, canonical output-size bound, and
standard polynomial-time endpoint all use Undec.Core.Holant's public natural and product
encodings.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2NaturalAddition

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- Natural addition with an optional incoming unit carry. -/
def addWithCarry
    (incomingCarry : Bool)
    (values : ℕ × ℕ) : ℕ :=
  values.1 + values.2 + incomingCarry.toNat

/-- Exact canonical run inherited from the raw-word addition machine. -/
def addWithCarry_evalsInTime
    (incomingCarry : Bool)
    (first second : ℕ) :
    StateTransition.EvalsToInTime
      (TM2BinaryAddition.machine incomingCarry).step
      (Turing.initList
        (TM2BinaryAddition.machine incomingCarry)
        ((prodBitEncoding
            natBitEncoding natBitEncoding).encode
          (first, second)))
      (some
        (Turing.haltList
          (TM2BinaryAddition.machine incomingCarry)
          (natBitEncoding.encode
            (addWithCarry incomingCarry
              (first, second)))))
      (TM2BinaryAddition.additionTime
        incomingCarry
        (natBitEncoding.encode first)
        (natBitEncoding.encode second)) := by
  have run :=
    TM2BinaryAddition.sumWords_evalsInTime
      incomingCarry
      (natBitEncoding.encode first)
      (natBitEncoding.encode second)
  have answer :=
    binarySumWords_encodeNat
      incomingCarry first second
  simpa only [prodBitEncoding_encode,
    bitstringEncoding_encode,
    TM2BinaryAddition.sumWords,
    addWithCarry, answer] using run

/-- The inherited exact run fits `4X+4` in canonical encoded-pair length. -/
theorem addWithCarry_time_le
    (incomingCarry : Bool)
    (first second : ℕ) :
    TM2BinaryAddition.additionTime
        incomingCarry
        (natBitEncoding.encode first)
        (natBitEncoding.encode second) ≤
      4 *
          (prodBitEncoding
              natBitEncoding natBitEncoding).size
            (first, second) +
        4 := by
  have bound :=
    TM2BinaryAddition.additionTime_le
      incomingCarry
      (natBitEncoding.encode first)
      (natBitEncoding.encode second)
  simpa only [BitEncoding.size,
    prodBitEncoding_encode,
    bitstringEncoding_encode] using bound

/-- Canonical addition output has linear size in the exact encoded pair. -/
theorem addWithCarry_size_le
    (incomingCarry : Bool)
    (first second : ℕ) :
    natBitEncoding.size
        (addWithCarry incomingCarry
          (first, second)) ≤
      (prodBitEncoding
          natBitEncoding natBitEncoding).size
        (first, second) +
        1 := by
  have bound :=
    TM2BinaryAddition.sumWords_size_le
      incomingCarry
      (natBitEncoding.encode first)
      (natBitEncoding.encode second)
  have answer :=
    binarySumWords_encodeNat
      incomingCarry first second
  simpa only [BitEncoding.size,
    TM2BinaryAddition.sumWords,
    answer, addWithCarry, prodBitEncoding_encode,
    bitstringEncoding_encode] using bound

/-- Canonical addition has polynomial output size under the exact product
encoding. -/
theorem addWithCarry_polynomialOutputSize
    (incomingCarry : Bool) :
    PolynomialOutputSize
      (prodBitEncoding natBitEncoding natBitEncoding)
      natBitEncoding
      (addWithCarry incomingCarry) := by
  refine ⟨1, 1, ?_⟩
  rintro ⟨first, second⟩
  have bound :=
    addWithCarry_size_le
      incomingCarry first second
  simpa using bound

/-- Explicit standard-machine witness for canonical addition with fixed
incoming carry. -/
noncomputable def addWithCarryPolytimeWitness
    (incomingCarry : Bool) :
    Turing.TM2ComputableInPolyTime
      (prodBitEncoding
        natBitEncoding natBitEncoding).encode
      natBitEncoding.encode
      (addWithCarry incomingCarry) where
  tm := TM2BinaryAddition.machine incomingCarry
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 4 * Polynomial.X + 4
  outputsFun values := by
    rcases values with ⟨first, second⟩
    unfold Turing.TM2OutputsInTime
    have run :=
      EvalsToInTime.mono
        (secondBound :=
          Polynomial.eval
            ((prodBitEncoding
                natBitEncoding natBitEncoding).encode
              (first, second)).length
            (4 * Polynomial.X + 4))
        (addWithCarry_evalsInTime
          incomingCarry first second)
        (by
          simp only [Polynomial.eval_add,
            Polynomial.eval_mul,
            Polynomial.eval_ofNat,
            Polynomial.eval_X]
          simpa [BitEncoding.size] using
            addWithCarry_time_le
              incomingCarry first second)
    convert run using 1 <;> simp

/-- Canonical addition with fixed incoming carry reaches Undec.Core.Holant's standard
polynomial-time endpoint. -/
theorem addWithCarry_polytime
    (incomingCarry : Bool) :
    PolytimeComputable
      (prodBitEncoding natBitEncoding natBitEncoding)
      natBitEncoding
      (addWithCarry incomingCarry) :=
  ⟨addWithCarryPolytimeWitness incomingCarry⟩

/-- Ordinary natural addition. -/
abbrev add : ℕ × ℕ → ℕ :=
  addWithCarry false

/-- Natural addition with one extra unit. -/
abbrev addOne : ℕ × ℕ → ℕ :=
  addWithCarry true

@[simp]
theorem add_apply
    (first second : ℕ) :
    add (first, second) = first + second := by
  simp [addWithCarry]

@[simp]
theorem addOne_apply
    (first second : ℕ) :
    addOne (first, second) =
      first + second + 1 := by
  simp [addWithCarry]

/-- Ordinary natural addition is polynomial-time. -/
theorem add_polytime :
    PolytimeComputable
      (prodBitEncoding natBitEncoding natBitEncoding)
      natBitEncoding
      add :=
  addWithCarry_polytime false

/-- Natural addition with one extra unit is polynomial-time. -/
theorem addOne_polytime :
    PolytimeComputable
      (prodBitEncoding natBitEncoding natBitEncoding)
      natBitEncoding
      addOne :=
  addWithCarry_polytime true

end Undec.Core.Holant.Complexity.TM2NaturalAddition
