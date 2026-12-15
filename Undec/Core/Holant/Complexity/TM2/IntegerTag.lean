module

public import Undec.Core.Holant.Complexity.BitModel
public import Undec.Core.Holant.Complexity.SizeRelation
public import Undec.Core.Holant.Complexity.TM2.Run
public import Undec.Core.Holant.Complexity.TM2.WordStructural
public import Undec.Core.Holant.Encoding.Integer
public import Undec.Core.Holant.Encoding.Product
public import Mathlib.Tactic

/-!
# Integer constructor tags as a routed product

The canonical integer code is a constructor bit followed by a natural
payload. The generic product code for `Bool × ℕ` adds a fixed frame around
the constructor bit. Both directions are single-step finite TM2 programs.
The payload is the `negSucc` parameter for negative integers, so no
arithmetic is hidden in this representation change.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2IntegerTag

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- `true` denotes the negative constructor, with its predecessor payload. -/
def tagPayload : ℤ → Bool × ℕ
  | .ofNat value => (false, value)
  | .negSucc value => (true, value)

def fromTagPayload : Bool × ℕ → ℤ
  | (false, value) => Int.ofNat value
  | (true, value) => Int.negSucc value

@[simp] theorem fromTagPayload_tagPayload (value : ℤ) :
    fromTagPayload (tagPayload value) = value := by
  cases value <;> rfl

@[simp] theorem tagPayload_fromTagPayload (value : Bool × ℕ) :
    tagPayload (fromTagPayload value) = value := by
  rcases value with ⟨tag, payload⟩
  cases tag <;> rfl

@[simp] theorem tagPayload_encode (value : ℤ) :
    (prodBitEncoding boolBitEncoding natBitEncoding).encode
      (tagPayload value) =
        false :: (intBitEncoding.encode value).head! ::
          true :: (intBitEncoding.encode value).tail := by
  cases value <;>
    rfl

@[simp] theorem tagPayload_size (value : ℤ) :
    (prodBitEncoding boolBitEncoding natBitEncoding).size
      (tagPayload value) =
        intBitEncoding.size value + 2 := by
  cases value <;>
    simp only [tagPayload, prodBitEncoding_size,
      boolBitEncoding_size, natBitEncoding_size,
      intBitEncoding_size_ofNat,
      intBitEncoding_size_negSucc] <;>
    omega

/-- Insert the three-bit product frame around the integer constructor tag. -/
abbrev toProductMachine : Turing.FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m _ :=
    .pop () (fun _ tag => tag)
      (.push () (fun _ => true)
        (.push () (fun state => state.getD false)
          (.push () (fun _ => false)
            (.load (fun _ => none) .halt))))

theorem toProduct_step (tag : Bool) (payload : List Bool) :
    toProductMachine.step
      (Turing.initList toProductMachine (tag :: payload)) =
        some (Turing.haltList toProductMachine
          (false :: tag :: true :: payload)) := by
  rfl

def toProduct_run (tag : Bool) (payload : List Bool) :
    StateTransition.EvalsToInTime toProductMachine.step
      (Turing.initList toProductMachine (tag :: payload))
      (some (Turing.haltList toProductMachine
        (false :: tag :: true :: payload))) 1 :=
  evalsToInTime_one toProductMachine.step
    (toProduct_step tag payload)

noncomputable def toProductPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      intBitEncoding.encode
      (prodBitEncoding boolBitEncoding natBitEncoding).encode
      tagPayload where
  tm := toProductMachine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun value := by
    unfold Turing.TM2OutputsInTime
    cases value with
    | ofNat payload =>
        simpa [tagPayload, intBitEncoding,
          prodBitEncoding_encode,
          productFirstFrame, boolBitEncoding_encode,
          natBitEncoding_encode, intBitEncoding_encode_ofNat]
          using toProduct_run false
            (natBitEncoding.encode payload)
    | negSucc payload =>
        simpa [tagPayload, intBitEncoding,
          prodBitEncoding_encode,
          productFirstFrame, boolBitEncoding_encode,
          natBitEncoding_encode, intBitEncoding_encode_negSucc]
          using toProduct_run true
            (natBitEncoding.encode payload)

theorem toProduct_polytime :
    PolytimeComputable intBitEncoding
      (prodBitEncoding boolBitEncoding natBitEncoding)
      tagPayload :=
  ⟨toProductPolytimeWitness⟩

theorem toProduct_polynomialOutputSize :
    PolynomialOutputSize intBitEncoding
      (prodBitEncoding boolBitEncoding natBitEncoding)
      tagPayload := by
  refine ⟨3, 1, ?_⟩
  intro value
  change
    (prodBitEncoding boolBitEncoding natBitEncoding).size
        (tagPayload value) ≤
      3 * (intBitEncoding.size value + 1) ^ 1
  rw [tagPayload_size]
  simp only [pow_one]
  omega

/-- Strip the product frame and retain the constructor bit. -/
abbrev fromProductMachine : Turing.FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m _ :=
    .pop () (fun _ _ => none)
      (.pop () (fun _ tag => tag)
        (.pop () (fun state _ => state)
          (.push () (fun state => state.getD false)
            (.load (fun _ => none) .halt))))

theorem fromProduct_step (tag : Bool) (payload : List Bool) :
    fromProductMachine.step
      (Turing.initList fromProductMachine
        (false :: tag :: true :: payload)) =
        some (Turing.haltList fromProductMachine
          (tag :: payload)) := by
  rfl

def fromProduct_run (tag : Bool) (payload : List Bool) :
    StateTransition.EvalsToInTime fromProductMachine.step
      (Turing.initList fromProductMachine
        (false :: tag :: true :: payload))
      (some (Turing.haltList fromProductMachine
        (tag :: payload))) 1 :=
  evalsToInTime_one fromProductMachine.step
    (fromProduct_step tag payload)

noncomputable def fromProductPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      (prodBitEncoding boolBitEncoding natBitEncoding).encode
      intBitEncoding.encode
      fromTagPayload where
  tm := fromProductMachine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun value := by
    unfold Turing.TM2OutputsInTime
    rcases value with ⟨tag, payload⟩
    cases tag <;>
      simpa [fromTagPayload, intBitEncoding,
        prodBitEncoding_encode,
        productFirstFrame, boolBitEncoding_encode,
        natBitEncoding_encode, intBitEncoding_encode_ofNat,
        intBitEncoding_encode_negSucc]
        using fromProduct_run _
          (natBitEncoding.encode payload)

theorem fromProduct_polytime :
    PolytimeComputable
      (prodBitEncoding boolBitEncoding natBitEncoding)
      intBitEncoding fromTagPayload :=
  ⟨fromProductPolytimeWitness⟩

theorem fromProduct_polynomialOutputSize :
    PolynomialOutputSize
      (prodBitEncoding boolBitEncoding natBitEncoding)
      intBitEncoding fromTagPayload := by
  refine ⟨1, 1, ?_⟩
  intro value
  rcases value with ⟨tag, payload⟩
  cases tag <;>
    simp only [fromTagPayload, prodBitEncoding_size,
      boolBitEncoding_size, natBitEncoding_size,
      intBitEncoding_size_ofNat,
      intBitEncoding_size_negSucc,
      pow_one, one_mul] <;>
    omega

/-- A natural becomes a nonnegative integer by prepending the positive
constructor bit to its existing canonical payload. -/
noncomputable def naturalToIntegerPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      natBitEncoding.encode
      intBitEncoding.encode
      (fun value : ℕ => (value : ℤ)) where
  tm := TM2WordStructural.prependMachine false
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun value := by
    unfold Turing.TM2OutputsInTime
    simpa [natBitEncoding_encode,
      intBitEncoding] using
      TM2WordStructural.prepend_evalsInTime
        false (natBitEncoding.encode value)

theorem naturalToInteger_polytime :
    PolytimeComputable natBitEncoding
      intBitEncoding (fun value : ℕ => (value : ℤ)) :=
  ⟨naturalToIntegerPolytimeWitness⟩

theorem naturalToInteger_polynomialOutputSize :
    PolynomialOutputSize natBitEncoding
      intBitEncoding
      (fun value : ℕ => (value : ℤ)) := by
  refine ⟨1, 1, ?_⟩
  intro value
  simp only [pow_one, one_mul]
  change
    intBitEncoding.size (Int.ofNat value) ≤
      (natBitEncoding.size value + 1)
  rw [intBitEncoding_size_ofNat,
    natBitEncoding_size]

end Undec.Core.Holant.Complexity.TM2IntegerTag
