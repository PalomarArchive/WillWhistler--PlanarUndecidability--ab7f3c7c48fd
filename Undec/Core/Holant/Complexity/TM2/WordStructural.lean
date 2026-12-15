module

public import Undec.Core.Holant.Complexity.BitModel
public import Undec.Core.Holant.Complexity.SizeRelation
public import Undec.Core.Holant.Complexity.TM2.Run

/-!
# Constant-time structural operations on raw words

When a finite TM2 uses the same stack as its input and output stack, deleting
or prepending one bit needs no copy pass.  This module exposes exact one-step
machines for:

* `List.tail`;
* prepending one fixed Boolean.

These are representation-level primitives.  Their natural-number clients
live separately and use the public little-endian encoding equations.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2WordStructural

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- Delete the first bit of the shared input/output stack. -/
abbrev tailMachine : Turing.FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Unit
  initialState := ()
  m _ :=
    .pop () (fun _ _ => ()) .halt

/-- Prepend one fixed bit to the shared input/output stack. -/
abbrev prependMachine
    (bit : Bool) : Turing.FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Unit
  initialState := ()
  m _ :=
    .push () (fun _ => bit) .halt

/-- The tail machine performs its complete transformation in one step. -/
theorem tail_step
    (word : List Bool) :
    tailMachine.step
        (Turing.initList tailMachine word) =
      some
        (Turing.haltList tailMachine word.tail) := by
  cases word <;> rfl

/-- The prepend machine performs its complete transformation in one step. -/
theorem prepend_step
    (bit : Bool)
    (word : List Bool) :
    (prependMachine bit).step
        (Turing.initList
          (prependMachine bit) word) =
      some
        (Turing.haltList
          (prependMachine bit) (bit :: word)) :=
  rfl

/-- Exact one-step run of word tail. -/
def tail_evalsInTime
    (word : List Bool) :
    StateTransition.EvalsToInTime
      tailMachine.step
      (Turing.initList tailMachine word)
      (some
        (Turing.haltList tailMachine word.tail))
      1 :=
  evalsToInTime_one tailMachine.step
    (tail_step word)

/-- Exact one-step run of fixed-bit prepending. -/
def prepend_evalsInTime
    (bit : Bool)
    (word : List Bool) :
    StateTransition.EvalsToInTime
      (prependMachine bit).step
      (Turing.initList
        (prependMachine bit) word)
      (some
        (Turing.haltList
          (prependMachine bit) (bit :: word)))
      1 :=
  evalsToInTime_one
    (prependMachine bit).step
    (prepend_step bit word)

/-- Standard-machine witness for deleting the first raw-word bit. -/
noncomputable def tailPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      bitstringEncoding.encode
      bitstringEncoding.encode
      List.tail where
  tm := tailMachine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun word := by
    unfold Turing.TM2OutputsInTime
    simpa using tail_evalsInTime word

/-- Standard-machine witness for prepending one fixed bit. -/
noncomputable def prependPolytimeWitness
    (bit : Bool) :
    Turing.TM2ComputableInPolyTime
      bitstringEncoding.encode
      bitstringEncoding.encode
      (List.cons bit) where
  tm := prependMachine bit
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun word := by
    unfold Turing.TM2OutputsInTime
    simpa using prepend_evalsInTime bit word

/-- Deleting a head bit cannot increase raw-word size. -/
theorem tail_size_le
    (word : List Bool) :
    bitstringEncoding.size word.tail ≤
      bitstringEncoding.size word := by
  simp

/-- Word tail has polynomial output size. -/
theorem tail_polynomialOutputSize :
    PolynomialOutputSize
      bitstringEncoding bitstringEncoding
      List.tail := by
  refine ⟨1, 1, ?_⟩
  intro word
  have hsize := tail_size_le word
  simpa using hsize.trans
    (Nat.le_add_right
      (bitstringEncoding.size word) 1)

/-- Prepending one bit adds exactly one encoded bit. -/
@[simp]
theorem prepend_size
    (bit : Bool)
    (word : List Bool) :
    bitstringEncoding.size (bit :: word) =
      bitstringEncoding.size word + 1 := by
  simp

/-- Fixed-bit prepending has polynomial output size. -/
theorem prepend_polynomialOutputSize
    (bit : Bool) :
    PolynomialOutputSize
      bitstringEncoding bitstringEncoding
      (List.cons bit) := by
  refine ⟨1, 1, ?_⟩
  intro word
  simp

/-- Word tail reaches the standard polynomial-time endpoint. -/
theorem tail_polytime :
    PolytimeComputable
      bitstringEncoding bitstringEncoding
      List.tail :=
  ⟨tailPolytimeWitness⟩

/-- Prepending one fixed bit reaches the standard polynomial-time endpoint. -/
theorem prepend_polytime
    (bit : Bool) :
    PolytimeComputable
      bitstringEncoding bitstringEncoding
      (List.cons bit) :=
  ⟨prependPolytimeWitness bit⟩

end Undec.Core.Holant.Complexity.TM2WordStructural
