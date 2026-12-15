module

public import Undec.Core.Holant.Reduction.FiniteQueryComposition
public import Undec.Core.Holant.Statement.EncodingSize
public import Undec.Core.Holant.Complexity.PolynomialBound
public import Mathlib.Tactic

/-!
# Encoded finite-query reductions

The source, target, and their value types each carry a public alphabet word.
This includes reductions through a non-Boolean intermediate source such as a
planar Potts instance. The semantic composition is inherited from
`FiniteQuery`. The two transcript bounds are proved to compose here.

`compWithMachines` keeps the remaining finite list-machine obligations
visible: it does not infer polynomial-time composition merely from the two
stage machine certificates.
-/

@[expose] public section

namespace Undec.Core.Holant.Reduction.Exact

open Undec.Core.Holant.Statement

structure EncodedFiniteQuery
    {Source Target SourceValue TargetValue : Type}
    (encodeSource : Source → List Alphabet)
    (encodeSourceValue : SourceValue → List Alphabet)
    (encodeTarget : Target → List Alphabet)
    (encodeTargetValue : TargetValue → List Alphabet)
    (source : Source → SourceValue) (target : Target → TargetValue)
    extends FiniteQuery source target where
  queriesPolynomialTime : Nonempty
    (Turing.TM2ComputableInPolyTime encodeSource
      (encodeList encodeTarget) queries)
  recoveryPolynomialTime : Nonempty
    (Turing.TM2ComputableInPolyTime
      (encodePair encodeSource (encodeList encodeTargetValue))
      encodeSourceValue (fun xy => recover xy.1 xy.2))
  queryLengthBound : ∃ bound : Polynomial ℕ, ∀ input,
    (encodeList encodeTarget (queries input)).length ≤
      bound.eval (encodeSource input).length
  responseLengthBound : ∃ bound : Polynomial ℕ, ∀ input,
    (encodeList encodeTargetValue ((queries input).map target)).length ≤
      bound.eval (encodeSource input).length

private theorem encodeList_length_append_le {α : Type}
    (encode : α → List Alphabet) (first second : List α) :
    (encodeList encode (first ++ second)).length ≤
      (encodeList encode first).length +
        (encodeList encode second).length := by
  simp only [encodeList_length, List.map_append, List.sum_append]
  omega

private theorem encodeList_length_flatMap_le_sum
    {α β : Type} (encode : β → List Alphabet)
    (xs : List α) (f : α → List β) :
    (encodeList encode (xs.flatMap f)).length ≤
      2 + (xs.map fun x => (encodeList encode (f x)).length).sum := by
  induction xs with
  | nil => simp [encodeList_length]
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
      have h := encodeList_length_append_le encode (f x) (xs.flatMap f)
      omega

private theorem encodeList_element_length_le
    {α : Type} (encode : α → List Alphabet)
    (xs : List α) {x : α} (hx : x ∈ xs) :
    (encode x).length ≤ (encodeList encode xs).length := by
  have hm : 1 + (encode x).length ∈
      xs.map (fun y => 1 + (encode y).length) :=
    List.mem_map.mpr ⟨x, hx, rfl⟩
  have hs := List.le_sum_of_mem hm
  rw [encodeList_length]
  omega

private theorem encodeList_length_flatMap_le_mul
    {α β : Type} (encode : β → List Alphabet)
    (xs : List α) (f : α → List β) (bound : ℕ)
    (hbound : ∀ x ∈ xs,
      (encodeList encode (f x)).length ≤ bound) :
    (encodeList encode (xs.flatMap f)).length ≤
      2 + xs.length * bound := by
  have hsum := List.sum_le_length_nsmul
    (xs.map fun x => (encodeList encode (f x)).length)
    bound (by
      intro length hlength
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hlength
      exact hbound x hx)
  have hflat := encodeList_length_flatMap_le_sum encode xs f
  have hsum' : (xs.map fun x => (encodeList encode (f x)).length).sum ≤
      xs.length * bound := by
    simpa [nsmul_eq_mul, Nat.mul_comm] using hsum
  omega


/-- A polynomial transcript bound survives ordered batching of a second
query generator over every first-stage query. -/
theorem encodedFlatMap_bound
    {Source Middle Last : Type}
    (encodeSource : Source → List Alphabet)
    (encodeMiddle : Middle → List Alphabet)
    (encodeLast : Last → List Alphabet)
    (firstQueries : Source → List Middle)
    (secondQueries : Middle → List Last)
    (firstBound secondBound : Polynomial ℕ)
    (hfirst : ∀ input,
      (encodeList encodeMiddle (firstQueries input)).length ≤
        firstBound.eval (encodeSource input).length)
    (hsecond : ∀ middle,
      (encodeList encodeLast (secondQueries middle)).length ≤
        secondBound.eval (encodeMiddle middle).length) :
    ∀ input,
      (encodeList encodeLast
        ((firstQueries input).flatMap secondQueries)).length ≤
      (Polynomial.C 2 +
        firstBound * secondBound.comp firstBound).eval
          (encodeSource input).length := by
  intro input
  let xs := firstQueries input
  let M := (encodeList encodeMiddle xs).length
  let N := (encodeSource input).length
  have hM : M ≤ firstBound.eval N := hfirst input
  have hpart : ∀ x ∈ xs,
      (encodeList encodeLast (secondQueries x)).length ≤
        secondBound.eval M := by
    intro x hx
    exact (hsecond x).trans
      ((Undec.Core.Holant.Complexity.polynomial_eval_mono secondBound)
        (encodeList_element_length_le encodeMiddle xs hx))
  have hflat := encodeList_length_flatMap_le_mul
    encodeLast xs secondQueries (secondBound.eval M) hpart
  have hlength : xs.length ≤ M :=
    Statement.list_length_le_encodeList_length encodeMiddle xs
  have hq : secondBound.eval M ≤
      secondBound.eval (firstBound.eval N) :=
    (Undec.Core.Holant.Complexity.polynomial_eval_mono secondBound) hM
  calc
    (encodeList encodeLast
      ((firstQueries input).flatMap secondQueries)).length ≤
        2 + xs.length * secondBound.eval M := hflat
    _ ≤ 2 + M * secondBound.eval M := by
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hlength) _
    _ ≤ 2 + firstBound.eval N *
        secondBound.eval (firstBound.eval N) := by
      exact Nat.add_le_add_left (Nat.mul_le_mul hM hq) _
    _ ≤ (Polynomial.C 2 +
        firstBound * secondBound.comp firstBound).eval
          (encodeSource input).length := by
      simp [N]
  exact le_rfl


namespace EncodedFiniteQuery

variable {Source Middle Last SourceValue MiddleValue LastValue : Type}
variable {encodeSource : Source → List Alphabet}
variable {encodeSourceValue : SourceValue → List Alphabet}
variable {encodeMiddle : Middle → List Alphabet}
variable {encodeMiddleValue : MiddleValue → List Alphabet}
variable {encodeLast : Last → List Alphabet}
variable {encodeLastValue : LastValue → List Alphabet}
variable {source : Source → SourceValue}
variable {middle : Middle → MiddleValue}
variable {last : Last → LastValue}

/-- The concatenated query transcript has a polynomial bound derived solely
from the two stage query bounds, including the list framing overhead. -/
theorem comp_queryLengthBound
    (initial : EncodedFiniteQuery encodeSource encodeSourceValue
      encodeMiddle encodeMiddleValue source middle)
    (second : EncodedFiniteQuery encodeMiddle encodeMiddleValue
      encodeLast encodeLastValue middle last) :
    ∃ bound : Polynomial ℕ, ∀ input,
      (encodeList encodeLast
        ((second.toFiniteQuery.comp initial.toFiniteQuery).queries input)).length ≤
        bound.eval (encodeSource input).length := by
  obtain ⟨firstBound, hfirst⟩ := initial.queryLengthBound
  obtain ⟨secondBound, hsecond⟩ := second.queryLengthBound
  refine ⟨Polynomial.C 2 + firstBound * secondBound.comp firstBound, ?_⟩
  intro input
  exact encodedFlatMap_bound encodeSource encodeMiddle encodeLast
    initial.queries second.queries firstBound secondBound hfirst hsecond input

/-- The final oracle-response transcript is polynomially bounded as well.
The first stage's response bound is used later for the intermediate recovery
machine, not for this final oracle transcript. -/
theorem comp_responseLengthBound
    (initial : EncodedFiniteQuery encodeSource encodeSourceValue
      encodeMiddle encodeMiddleValue source middle)
    (second : EncodedFiniteQuery encodeMiddle encodeMiddleValue
      encodeLast encodeLastValue middle last) :
    ∃ bound : Polynomial ℕ, ∀ input,
      (encodeList encodeLastValue
        (((second.toFiniteQuery.comp initial.toFiniteQuery).queries input).map last)).length ≤
        bound.eval (encodeSource input).length := by
  obtain ⟨firstBound, hfirst⟩ := initial.queryLengthBound
  obtain ⟨secondBound, hsecond⟩ := second.responseLengthBound
  refine ⟨Polynomial.C 2 + firstBound * secondBound.comp firstBound, ?_⟩
  intro input
  simpa only [FiniteQuery.comp_queries, List.map_flatMap] using
    (encodedFlatMap_bound encodeSource encodeMiddle encodeLastValue
      initial.queries (fun query => (second.queries query).map last)
      firstBound secondBound hfirst hsecond input)


/-- Assemble a composed encoded reduction once machines for the two
list-processing functions are supplied. Both transcript bounds and the
exact answer equation are derived; the machine witnesses remain explicit
obligations for the general case. -/
def compWithMachines
    (initial : EncodedFiniteQuery encodeSource encodeSourceValue
      encodeMiddle encodeMiddleValue source middle)
    (second : EncodedFiniteQuery encodeMiddle encodeMiddleValue
      encodeLast encodeLastValue middle last)
    (queryMachine : Nonempty
      (Turing.TM2ComputableInPolyTime encodeSource
        (encodeList encodeLast)
        (fun input =>
          (second.toFiniteQuery.comp initial.toFiniteQuery).queries input)))
    (recoveryMachine : Nonempty
      (Turing.TM2ComputableInPolyTime
        (encodePair encodeSource (encodeList encodeLastValue))
        encodeSourceValue
        (fun xy =>
          (second.toFiniteQuery.comp initial.toFiniteQuery).recover
            xy.1 xy.2))) :
    EncodedFiniteQuery encodeSource encodeSourceValue
      encodeLast encodeLastValue source last where
  toFiniteQuery := second.toFiniteQuery.comp initial.toFiniteQuery
  queriesPolynomialTime := queryMachine
  recoveryPolynomialTime := recoveryMachine
  queryLengthBound := comp_queryLengthBound initial second
  responseLengthBound := comp_responseLengthBound initial second

end EncodedFiniteQuery

end Undec.Core.Holant.Reduction.Exact
