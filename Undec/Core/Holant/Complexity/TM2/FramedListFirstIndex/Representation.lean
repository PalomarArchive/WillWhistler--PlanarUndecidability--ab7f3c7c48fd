module

public import Undec.Core.Holant.Complexity.TM2.FramedListFirstIndex.Endpoint

/-!
# Representation bridge for framed-list first index

The audited machine compares literal Boolean words.  This module transports
that result to an arbitrary injective `BitEncoding`: semantic equality is
exactly equality of encoded words, and the public semantic list encoding is
bit-for-bit the raw framed-word input consumed by the machine.

Keeping this bridge separate leaves the physical scanner auditable without
any typeclass or representation transport.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2FramedListFirstIndex

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- First semantic occurrence, defaulting to list length when absent. -/
def firstIndexValues
    {α : Type*} [BEq α]
    (input : α × List α) : ℕ :=
  input.2.idxOf input.1

/-- Public semantic product encoding accepted by the raw-word machine. -/
abbrev semanticInputEncoding
    {α : Type*}
    (encoding : BitEncoding α) :
    BitEncoding (α × List α) :=
  prodBitEncoding encoding (listBitEncoding encoding)

/-- Mapping an injective encoding across a list preserves first-occurrence
indices. -/
theorem idxOf_map_encode
    {α : Type*} [BEq α] [LawfulBEq α]
    (encoding : BitEncoding α)
    (target : α)
    (values : List α) :
    (values.map encoding.encode).idxOf
        (encoding.encode target) =
      values.idxOf target := by
  induction values with
  | nil =>
      simp
  | cons value values induction =>
      by_cases hequal : value = target
      · subst value
        simp
      · have hencoded :
            encoding.encode value ≠
              encoding.encode target := by
          intro equality
          exact hequal
            (encoding.encode_injective equality)
        rw [List.map_cons,
          List.idxOf_cons_ne _ hencoded,
          List.idxOf_cons_ne _ hequal,
          induction]

/-- The semantic input and its raw representation are literally the same
public Boolean word. -/
theorem rawInput_encode_eq
    {α : Type*}
    (encoding : BitEncoding α)
    (target : α)
    (values : List α) :
    inputEncoding.encode
        (encoding.encode target,
          values.map encoding.encode) =
      (semanticInputEncoding encoding).encode
        (target, values) := by
  rw [prodBitEncoding_encode,
    prodBitEncoding_encode]
  simp only [bitstringEncoding_encode]
  congr 1
  simpa only [bitstringEncoding_encode] using
    (listBitEncoding_encode_map_of_encode_eq
      encoding bitstringEncoding encoding.encode
      (fun value => bitstringEncoding_encode
        (encoding.encode value))
      values)

/-- Raw and semantic first-index functions agree under representation. -/
theorem firstIndexWords_map_encode
    {α : Type*} [BEq α] [LawfulBEq α]
    (encoding : BitEncoding α)
    (target : α)
    (values : List α) :
    firstIndexWords
        (encoding.encode target,
          values.map encoding.encode) =
      firstIndexValues (target, values) := by
  simp [firstIndexWords, firstIndexValues,
    idxOf_map_encode encoding target values]

/-- The semantic result has the same linear encoded-output bound as the
raw client. -/
theorem firstIndexValues_size_le
    {α : Type*} [BEq α] [LawfulBEq α]
    (encoding : BitEncoding α)
    (target : α)
    (values : List α) :
    outputEncoding.size
        (firstIndexValues (target, values)) ≤
      (semanticInputEncoding encoding).size
        (target, values) := by
  have rawBound :=
    firstIndex_size_le
      (encoding.encode target)
      (values.map encoding.encode)
  rw [firstIndexWords_map_encode
    encoding target values] at rawBound
  change
    outputEncoding.size
          (firstIndexValues (target, values)) ≤
      (inputEncoding.encode
        (encoding.encode target,
          values.map encoding.encode)).length
      at rawBound
  rw [rawInput_encode_eq encoding target values] at rawBound
  exact rawBound

/-- Semantic first occurrence has polynomial encoded-output growth under
every bit encoding. -/
theorem firstIndexValues_polynomialOutputSize
    {α : Type*} [BEq α] [LawfulBEq α]
    (encoding : BitEncoding α) :
    PolynomialOutputSize
      (semanticInputEncoding encoding)
      outputEncoding firstIndexValues := by
  refine ⟨1, 1, ?_⟩
  rintro ⟨target, values⟩
  have bound :=
    firstIndexValues_size_le encoding target values
  simpa using bound.trans
    (Nat.le_add_right
      ((semanticInputEncoding encoding).size
        (target, values)) 1)

/-- Explicit standard-machine witness for semantic first occurrence under
an arbitrary bit encoding. -/
noncomputable def firstIndexValuesPolytimeWitness
    {α : Type} [BEq α] [LawfulBEq α]
    (encoding : BitEncoding α) :
    Turing.TM2ComputableInPolyTime
      (semanticInputEncoding encoding).encode
      outputEncoding.encode
      firstIndexValues where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := firstIndexTimePolynomial
  outputsFun input := by
    unfold Turing.TM2OutputsInTime
    rcases input with ⟨target, values⟩
    have run :=
      EvalsToInTime.mono
        (secondBound :=
          Polynomial.eval
            (inputEncoding.encode
              (encoding.encode target,
                values.map encoding.encode)).length
            firstIndexTimePolynomial)
        (firstIndex_evalsInTime
          (encoding.encode target)
          (values.map encoding.encode))
        (by
          rw [firstIndexTimePolynomial_eval]
          simpa [BitEncoding.size] using
            firstIndexTime_le
              (encoding.encode target)
              (values.map encoding.encode))
    rw [rawInput_encode_eq encoding target values] at run
    simpa [firstIndexWords_map_encode
      encoding target values] using run

/-- Semantic first occurrence is polynomial-time under every injective bit
encoding. -/
theorem firstIndexValues_polytime
    {α : Type} [BEq α] [LawfulBEq α]
    (encoding : BitEncoding α) :
    PolytimeComputable
      (semanticInputEncoding encoding)
      outputEncoding firstIndexValues :=
  ⟨firstIndexValuesPolytimeWitness encoding⟩

end Undec.Core.Holant.Complexity.TM2FramedListFirstIndex
