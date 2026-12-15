module

public import Undec.Core.Holant.Complexity.Structured.FramedListSelect
public import Undec.Core.Holant.Complexity.Structured.FramedListMap
public import Undec.Core.Holant.Complexity.Structured.IndexedRetainedWordRow
public import Undec.Core.Holant.Complexity.Structured.RationalListSum
public import Undec.Core.Holant.Encoding.FinitePi
public import Mathlib.Tactic

/-!
# Fixed-length rational-coordinate vectors

The finite-Pi encoder stores the entries in index order. Its bit word is
exactly the ordinary framed-list word of those entries. This lets the
generic indexed retained-row machine implement pointwise vector addition
for any fixed dimension.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

local notation "rationalListEncoding" =>
  listBitEncoding ratBitEncoding

/-- Canonical finite-Pi encoding for rational-coordinate vectors. -/
abbrev rationalVectorEncoding (dimension : ℕ) :=
  finitePiBitEncoding
    (fun _ : Fin dimension => ratBitEncoding)

/-- A rational coordinate vector has the same bits as its ordered
framed list of coordinates. -/
theorem rationalVector_encode_eq_list
    (dimension : ℕ)
    (vector : Fin dimension → ℚ) :
    (rationalVectorEncoding dimension).encode vector =
      (rationalListEncoding).encode
        (List.ofFn vector) := by
  change
    (listBitEncoding bitstringEncoding).encode
      (List.ofFn fun i =>
        ratBitEncoding.encode (vector i)) = _
  rw [show
      (List.ofFn fun i =>
        ratBitEncoding.encode (vector i)) =
      (List.ofFn vector).map ratBitEncoding.encode by
        simp only [List.map_ofFn]
        rfl]
  exact listBitEncoding_encode_map_of_encode_eq
    ratBitEncoding bitstringEncoding
    ratBitEncoding.encode
    (by intro value; rfl)
    (List.ofFn vector)

/-- Read one fixed rational coordinate using framed-list selection. -/
noncomputable def rationalVectorGet
    (dimension : ℕ)
    (index : Fin dimension) :
    Program (Fin dimension → ℚ) ℚ
      (rationalVectorEncoding dimension)
      ratBitEncoding := by
  let fixedIndex :=
    constant rationalListEncoding
      natBitEncoding index.val
  let raw :=
    (selectFramedListGetD ratBitEncoding 0).comp
      (fixedIndex.fanout
        (Program.identity rationalListEncoding))
  exact
    {
      run := fun vector => vector index
      outputSize :=
        PolynomialOutputSize.transport_encoding
          (List.ofFn :
            (Fin dimension → ℚ) → List ℚ)
          (fun vector => vector index)
          (by intro vector;
              exact
                (rationalVector_encode_eq_list
                  dimension vector).symm)
          (by intro vector;
              simp [raw, fixedIndex])
          raw.outputSize
      polytime :=
        PolytimeComputable.transport_encoding
          (List.ofFn :
            (Fin dimension → ℚ) → List ℚ)
          (fun vector => vector index)
          (by intro vector;
              exact
                (rationalVector_encode_eq_list
                  dimension vector).symm)
          (by intro vector;
              simp [raw, fixedIndex])
          raw.polytime
    }

@[simp] theorem rationalVectorGet_run
    (dimension : ℕ)
    (index : Fin dimension)
    (vector : Fin dimension → ℚ) :
    (rationalVectorGet dimension index).run
        vector = vector index :=
  rfl

/-- Add a right framed row to a retained left framed row by index.
An absent left entry contributes zero. -/
noncomputable def rationalListPairwiseAddition :
    Program (List ℚ × List ℚ) (List ℚ)
      (prodBitEncoding rationalListEncoding
        rationalListEncoding)
      rationalListEncoding := by
  let retained :=
    projectFirst rationalListEncoding
      (prodBitEncoding natBitEncoding ratBitEncoding)
  let indexEntry :=
    projectSecond rationalListEncoding
      (prodBitEncoding natBitEncoding ratBitEncoding)
  let index :=
    (projectFirst natBitEncoding ratBitEncoding).comp
      indexEntry
  let entry :=
    (projectSecond natBitEncoding ratBitEncoding).comp
      indexEntry
  let selected :=
    (selectFramedListGetD ratBitEncoding 0).comp
      (index.fanout retained)
  let client :=
    rationalAddition.comp (selected.fanout entry)
  exact indexedRetainedWordRow client

@[simp] theorem rationalListPairwiseAddition_run
    (left right : List ℚ) :
    rationalListPairwiseAddition.run
      (left, right) =
        right.mapIdx fun index entry =>
          left[index]?.getD 0 + entry := by
  simp [rationalListPairwiseAddition]

/-- On two vectors of equal fixed length, the indexed row computes
pointwise addition without any default entries. -/
theorem rationalListPairwiseAddition_ofFn
    (dimension : ℕ)
    (left right : Fin dimension → ℚ) :
    rationalListPairwiseAddition.run
        (List.ofFn left, List.ofFn right) =
      List.ofFn (fun index =>
        left index + right index) := by
  rw [rationalListPairwiseAddition_run,
    List.mapIdx_eq_ofFn]
  simp only [List.length_ofFn]
  congr 1
  funext index
  simp

/-- Exact pointwise addition of rational-coordinate vectors of any fixed
dimension with a standard polynomial-time TM2 certificate. -/
noncomputable def rationalVectorAddition
    (dimension : ℕ) :
    Program
      ((Fin dimension → ℚ) × (Fin dimension → ℚ))
      (Fin dimension → ℚ)
      (prodBitEncoding
        (rationalVectorEncoding dimension)
        (rationalVectorEncoding dimension))
      (rationalVectorEncoding dimension) where
  run := fun input index => input.1 index + input.2 index
  outputSize :=
    PolynomialOutputSize.transport_encoding
      (fun input :
        (Fin dimension → ℚ) ×
          (Fin dimension → ℚ) =>
        (List.ofFn input.1, List.ofFn input.2))
      (fun input index =>
        input.1 index + input.2 index)
      (by
        rintro ⟨left, right⟩
        simp only [prodBitEncoding_encode]
        rw [rationalVector_encode_eq_list,
          rationalVector_encode_eq_list])
      (by
        rintro ⟨left, right⟩
        rw [rationalListPairwiseAddition_ofFn]
        exact
          (rationalVector_encode_eq_list
            dimension
            (fun index =>
              left index + right index)).symm)
      rationalListPairwiseAddition.outputSize
  polytime :=
    PolytimeComputable.transport_encoding
      (fun input :
        (Fin dimension → ℚ) ×
          (Fin dimension → ℚ) =>
        (List.ofFn input.1, List.ofFn input.2))
      (fun input index =>
        input.1 index + input.2 index)
      (by
        rintro ⟨left, right⟩
        simp only [prodBitEncoding_encode]
        rw [rationalVector_encode_eq_list,
          rationalVector_encode_eq_list])
      (by
        rintro ⟨left, right⟩
        rw [rationalListPairwiseAddition_ofFn]
        exact
          (rationalVector_encode_eq_list
            dimension
            (fun index =>
              left index + right index)).symm)
      rationalListPairwiseAddition.polytime

@[simp] theorem rationalVectorAddition_run
    (dimension : ℕ)
    (left right : Fin dimension → ℚ)
    (index : Fin dimension) :
    (rationalVectorAddition dimension).run
        (left, right) index =
      left index + right index :=
  rfl

/-- Apply one proved rational program independently at every coordinate. -/
noncomputable def rationalVectorMap
    (dimension : ℕ)
    (client : Program ℚ ℚ
      ratBitEncoding ratBitEncoding) :
    Program (Fin dimension → ℚ)
      (Fin dimension → ℚ)
      (rationalVectorEncoding dimension)
      (rationalVectorEncoding dimension) where
  run := fun vector index => client.run (vector index)
  outputSize :=
    PolynomialOutputSize.transport_encoding
      (List.ofFn :
        (Fin dimension → ℚ) → List ℚ)
      (fun vector index =>
        client.run (vector index))
      (by intro vector;
          exact
            (rationalVector_encode_eq_list
              dimension vector).symm)
      (by
        intro vector
        rw [mapFramedList_run]
        have hmap :
            (List.ofFn vector).map client.run =
              List.ofFn (fun index =>
                client.run (vector index)) := by
          simp only [List.map_ofFn]
          rfl
        rw [hmap]
        exact
          (rationalVector_encode_eq_list
            dimension
            (fun index =>
              client.run (vector index))).symm)
      (mapFramedList client).outputSize
  polytime :=
    PolytimeComputable.transport_encoding
      (List.ofFn :
        (Fin dimension → ℚ) → List ℚ)
      (fun vector index =>
        client.run (vector index))
      (by intro vector;
          exact
            (rationalVector_encode_eq_list
              dimension vector).symm)
      (by
        intro vector
        rw [mapFramedList_run]
        have hmap :
            (List.ofFn vector).map client.run =
              List.ofFn (fun index =>
                client.run (vector index)) := by
          simp only [List.map_ofFn]
          rfl
        rw [hmap]
        exact
          (rationalVector_encode_eq_list
            dimension
            (fun index =>
              client.run (vector index))).symm)
      (mapFramedList client).polytime

/-- Coordinatewise rational negation. -/
noncomputable def rationalVectorNegation
    (dimension : ℕ) :
    Program (Fin dimension → ℚ)
      (Fin dimension → ℚ)
      (rationalVectorEncoding dimension)
      (rationalVectorEncoding dimension) :=
  (rationalVectorMap dimension
    rationalNegation).transport
      (fun vector index => -vector index)
      (by intro vector; funext index;
          simp [rationalVectorMap])

@[simp] theorem rationalVectorNegation_run
    (dimension : ℕ)
    (vector : Fin dimension → ℚ)
    (index : Fin dimension) :
    (rationalVectorNegation dimension).run
        vector index =
      -vector index :=
  rfl

/-- Coordinatewise rational subtraction. -/
noncomputable def rationalVectorSubtraction
    (dimension : ℕ) :
    Program
      ((Fin dimension → ℚ) × (Fin dimension → ℚ))
      (Fin dimension → ℚ)
      (prodBitEncoding
        (rationalVectorEncoding dimension)
        (rationalVectorEncoding dimension))
      (rationalVectorEncoding dimension) := by
  let vectorEncoding :=
    rationalVectorEncoding dimension
  let first :=
    projectFirst vectorEncoding vectorEncoding
  let second :=
    projectSecond vectorEncoding vectorEncoding
  exact
    ((rationalVectorAddition dimension).comp
      (first.fanout
        ((rationalVectorNegation dimension).comp
          second))).transport
            (fun input index =>
              input.1 index - input.2 index)
            (by
              rintro ⟨left, right⟩
              funext index
              simp [first, second, sub_eq_add_neg])

@[simp] theorem rationalVectorSubtraction_run
    (dimension : ℕ)
    (left right : Fin dimension → ℚ)
    (index : Fin dimension) :
    (rationalVectorSubtraction dimension).run
        (left, right) index =
      left index - right index :=
  rfl

end Undec.Core.Holant.Complexity.Structured
