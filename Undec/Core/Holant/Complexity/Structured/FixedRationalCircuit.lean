module

public import Undec.Core.Holant.Complexity.Structured.FiniteRationalVector
public import Undec.Core.Holant.Complexity.Structured.FramedListAppend
public import Undec.Core.Holant.Complexity.Structured.FramedListSingleton
public import Mathlib.Tactic

/-!
# Fixed rational circuits

A fixed finite family of proof-carrying rational programs can be summed
or assembled into a fixed-length output vector. These combinators compile
each fixed circuit gate into standard TM2 composition and preserve exact
framed encodings.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

/-- Sum the outputs of a fixed finite family of rational programs. -/
noncomputable def sumFixedRationalPrograms
    {Input : Type}
    (inputEncoding : BitEncoding Input) :
    List (Program Input ℚ
      inputEncoding ratBitEncoding) →
      Program Input ℚ
        inputEncoding ratBitEncoding
  | [] =>
      constant inputEncoding ratBitEncoding 0
  | program :: programs =>
      rationalAddition.comp
        (program.fanout
          (sumFixedRationalPrograms
            inputEncoding programs))

@[simp] theorem sumFixedRationalPrograms_run
    {Input : Type}
    (inputEncoding : BitEncoding Input)
    (programs : List (Program Input ℚ
      inputEncoding ratBitEncoding))
    (input : Input) :
    (sumFixedRationalPrograms
      inputEncoding programs).run input =
        (programs.map fun program =>
          program.run input).sum := by
  induction programs with
  | nil =>
      rfl
  | cons program programs ih =>
      simp [sumFixedRationalPrograms, ih]

/-- Multiply the outputs of a fixed finite family of rational programs. -/
noncomputable def productFixedRationalPrograms
    {Input : Type}
    (inputEncoding : BitEncoding Input) :
    List (Program Input ℚ
      inputEncoding ratBitEncoding) →
      Program Input ℚ
        inputEncoding ratBitEncoding
  | [] =>
      constant inputEncoding ratBitEncoding 1
  | program :: programs =>
      rationalMultiplication.comp
        (program.fanout
          (productFixedRationalPrograms
            inputEncoding programs))

@[simp] theorem productFixedRationalPrograms_run
    {Input : Type}
    (inputEncoding : BitEncoding Input)
    (programs : List (Program Input ℚ
      inputEncoding ratBitEncoding))
    (input : Input) :
    (productFixedRationalPrograms
      inputEncoding programs).run input =
        (programs.map fun program =>
          program.run input).prod := by
  induction programs with
  | nil =>
      rfl
  | cons program programs ih =>
      simp [productFixedRationalPrograms, ih]

/-- Compile a fixed finite indexed sum. The finite index set is part of
the circuit, not part of its runtime input. -/
noncomputable def sumFixedFinsetPrograms
    {Input Index : Type}
    [DecidableEq Index]
    (inputEncoding : BitEncoding Input)
    (indices : Finset Index)
    (programs : Index →
      Program Input ℚ
        inputEncoding ratBitEncoding) :
    Program Input ℚ
      inputEncoding ratBitEncoding :=
  sumFixedRationalPrograms inputEncoding
    (indices.toList.map programs)

@[simp] theorem sumFixedFinsetPrograms_run
    {Input Index : Type}
    [DecidableEq Index]
    (inputEncoding : BitEncoding Input)
    (indices : Finset Index)
    (programs : Index →
      Program Input ℚ
        inputEncoding ratBitEncoding)
    (input : Input) :
    (sumFixedFinsetPrograms
      inputEncoding indices programs).run input =
        ∑ index ∈ indices,
          (programs index).run input := by
  simp [sumFixedFinsetPrograms]

/-- Compile a fixed finite indexed product. -/
noncomputable def productFixedFinsetPrograms
    {Input Index : Type}
    [DecidableEq Index]
    (inputEncoding : BitEncoding Input)
    (indices : Finset Index)
    (programs : Index →
      Program Input ℚ
        inputEncoding ratBitEncoding) :
    Program Input ℚ
      inputEncoding ratBitEncoding :=
  productFixedRationalPrograms inputEncoding
    (indices.toList.map programs)

@[simp] theorem productFixedFinsetPrograms_run
    {Input Index : Type}
    [DecidableEq Index]
    (inputEncoding : BitEncoding Input)
    (indices : Finset Index)
    (programs : Index →
      Program Input ℚ
        inputEncoding ratBitEncoding)
    (input : Input) :
    (productFixedFinsetPrograms
      inputEncoding indices programs).run input =
        ∏ index ∈ indices,
          (programs index).run input := by
  simp [productFixedFinsetPrograms]

/-- Assemble the outputs of a fixed family into a framed rational row. -/
noncomputable def listFixedRationalPrograms
    {Input : Type}
    (inputEncoding : BitEncoding Input) :
    List (Program Input ℚ
      inputEncoding ratBitEncoding) →
      Program Input (List ℚ)
        inputEncoding
        (listBitEncoding ratBitEncoding)
  | [] =>
      constant inputEncoding
        (listBitEncoding ratBitEncoding) []
  | program :: programs =>
      (appendFramedList ratBitEncoding).comp
        (((singletonFramedList ratBitEncoding).comp
          program).fanout
            (listFixedRationalPrograms
              inputEncoding programs))

@[simp] theorem listFixedRationalPrograms_run
    {Input : Type}
    (inputEncoding : BitEncoding Input)
    (programs : List (Program Input ℚ
      inputEncoding ratBitEncoding))
    (input : Input) :
    (listFixedRationalPrograms
      inputEncoding programs).run input =
        programs.map fun program =>
          program.run input := by
  induction programs with
  | nil =>
      rfl
  | cons program programs ih =>
      simp [listFixedRationalPrograms, ih]

/-- Compile a fixed indexed family of scalar programs into a rational
coordinate-vector program. -/
noncomputable def vectorFixedRationalPrograms
    {Input : Type}
    (inputEncoding : BitEncoding Input)
    (dimension : ℕ)
    (programs : Fin dimension →
      Program Input ℚ
        inputEncoding ratBitEncoding) :
    Program Input (Fin dimension → ℚ)
      inputEncoding
      (rationalVectorEncoding dimension) := by
  let raw :=
    listFixedRationalPrograms
      inputEncoding (List.ofFn programs)
  exact
    {
      run := fun input index =>
        (programs index).run input
      outputSize :=
        PolynomialOutputSize.transport_encoding
          (id : Input → Input)
          (fun input index =>
            (programs index).run input)
          (by intro input; rfl)
          (by
            intro input
            rw [listFixedRationalPrograms_run]
            simp only [id_eq]
            have hmap :
                (List.ofFn programs).map
                    (fun program => program.run input) =
                  List.ofFn (fun index =>
                    (programs index).run input) := by
              simp only [List.map_ofFn]
              rfl
            rw [hmap]
            exact
              (rationalVector_encode_eq_list
                dimension
                (fun index =>
                  (programs index).run input)).symm)
          raw.outputSize
      polytime :=
        PolytimeComputable.transport_encoding
          (id : Input → Input)
          (fun input index =>
            (programs index).run input)
          (by intro input; rfl)
          (by
            intro input
            rw [listFixedRationalPrograms_run]
            simp only [id_eq]
            have hmap :
                (List.ofFn programs).map
                    (fun program => program.run input) =
                  List.ofFn (fun index =>
                    (programs index).run input) := by
              simp only [List.map_ofFn]
              rfl
            rw [hmap]
            exact
              (rationalVector_encode_eq_list
                dimension
                (fun index =>
                  (programs index).run input)).symm)
          raw.polytime
    }

@[simp] theorem vectorFixedRationalPrograms_run
    {Input : Type}
    (inputEncoding : BitEncoding Input)
    (dimension : ℕ)
    (programs : Fin dimension →
      Program Input ℚ
        inputEncoding ratBitEncoding)
    (input : Input)
    (index : Fin dimension) :
    (vectorFixedRationalPrograms
      inputEncoding dimension programs).run
        input index =
      (programs index).run input :=
  rfl

end Undec.Core.Holant.Complexity.Structured
