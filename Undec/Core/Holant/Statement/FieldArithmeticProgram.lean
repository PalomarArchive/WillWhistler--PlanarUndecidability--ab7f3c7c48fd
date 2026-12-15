module

public import Undec.Core.Holant.Statement.CoordinateProgram
public import Mathlib.Tactic

/-!
# Standard-machine arithmetic in one fixed coefficient field

The chosen rational-coordinate equivalence gives each field value a
canonical bit encoding. Transporting the proved vector programs through
that exact encoding supplies field addition, negation, subtraction and
multiplication for every fixed presentation.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

/-- Encode a presented field value by its canonical rational coordinates. -/
noncomputable def Presentation.bitEncoding
    {d : ℕ} (P : Presentation d) :
    BitEncoding P.K where
  encode value :=
    (rationalVectorEncoding P.dimension).encode
      (P.coordinates value)
  decode bits :=
    (rationalVectorEncoding P.dimension).decode bits |>.map
      P.coordinates.symm
  decode_encode value := by
    simp

@[simp] theorem Presentation.bitEncoding_encode
    {d : ℕ} (P : Presentation d)
    (value : P.K) :
    P.bitEncoding.encode value =
      (rationalVectorEncoding P.dimension).encode
        (P.coordinates value) :=
  rfl

/-- Presented-field addition is a standard polynomial-time TM2 under
the rational-coordinate bit encoding. -/
noncomputable def Presentation.additionProgram
    {d : ℕ} (P : Presentation d) :
    Program (P.K × P.K) P.K
      (prodBitEncoding P.bitEncoding P.bitEncoding)
      P.bitEncoding where
  run := fun input => input.1 + input.2
  outputSize :=
    PolynomialOutputSize.transport_encoding
      (fun input : P.K × P.K =>
        (P.coordinates input.1,
          P.coordinates input.2))
      (fun input : P.K × P.K =>
        input.1 + input.2)
      (by rintro ⟨left, right⟩; rfl)
      (by
        rintro ⟨left, right⟩
        change
          (rationalVectorEncoding P.dimension).encode
              ((rationalVectorAddition P.dimension).run
                (P.coordinates left,
                  P.coordinates right)) =
            (rationalVectorEncoding P.dimension).encode
              (P.coordinates (left + right))
        rw [P.coordinates_add_eq]
        congr 1)
      (rationalVectorAddition P.dimension).outputSize
  polytime :=
    PolytimeComputable.transport_encoding
      (fun input : P.K × P.K =>
        (P.coordinates input.1,
          P.coordinates input.2))
      (fun input : P.K × P.K =>
        input.1 + input.2)
      (by rintro ⟨left, right⟩; rfl)
      (by
        rintro ⟨left, right⟩
        change
          (rationalVectorEncoding P.dimension).encode
              ((rationalVectorAddition P.dimension).run
                (P.coordinates left,
                  P.coordinates right)) =
            (rationalVectorEncoding P.dimension).encode
              (P.coordinates (left + right))
        rw [P.coordinates_add_eq]
        congr 1)
      (rationalVectorAddition P.dimension).polytime

@[simp] theorem Presentation.additionProgram_run
    {d : ℕ} (P : Presentation d)
    (left right : P.K) :
    P.additionProgram.run (left, right) =
      left + right :=
  rfl

/-- Presented-field multiplication uses the finite bilinear structure
constant circuit. -/
noncomputable def Presentation.multiplicationProgram
    {d : ℕ} (P : Presentation d) :
    Program (P.K × P.K) P.K
      (prodBitEncoding P.bitEncoding P.bitEncoding)
      P.bitEncoding where
  run := fun input => input.1 * input.2
  outputSize :=
    PolynomialOutputSize.transport_encoding
      (fun input : P.K × P.K =>
        (P.coordinates input.1,
          P.coordinates input.2))
      (fun input : P.K × P.K =>
        input.1 * input.2)
      (by rintro ⟨left, right⟩; rfl)
      (by
        rintro ⟨left, right⟩
        change
          (rationalVectorEncoding P.dimension).encode
              (P.coordinateMultiplicationProgram.run
                (P.coordinates left,
                  P.coordinates right)) =
            (rationalVectorEncoding P.dimension).encode
              (P.coordinates (left * right))
        rw [P.coordinates_mul_eq_coordinateMul]
        rfl)
      P.coordinateMultiplicationProgram.outputSize
  polytime :=
    PolytimeComputable.transport_encoding
      (fun input : P.K × P.K =>
        (P.coordinates input.1,
          P.coordinates input.2))
      (fun input : P.K × P.K =>
        input.1 * input.2)
      (by rintro ⟨left, right⟩; rfl)
      (by
        rintro ⟨left, right⟩
        change
          (rationalVectorEncoding P.dimension).encode
              (P.coordinateMultiplicationProgram.run
                (P.coordinates left,
                  P.coordinates right)) =
            (rationalVectorEncoding P.dimension).encode
              (P.coordinates (left * right))
        rw [P.coordinates_mul_eq_coordinateMul]
        rfl)
      P.coordinateMultiplicationProgram.polytime

@[simp] theorem Presentation.multiplicationProgram_run
    {d : ℕ} (P : Presentation d)
    (left right : P.K) :
    P.multiplicationProgram.run (left, right) =
      left * right :=
  rfl

/-- Presented-field negation follows from the pointwise rational circuit. -/
noncomputable def Presentation.negationProgram
    {d : ℕ} (P : Presentation d) :
    Program P.K P.K P.bitEncoding P.bitEncoding where
  run := fun value => -value
  outputSize :=
    PolynomialOutputSize.transport_encoding
      P.coordinates (fun value => -value)
      (by intro value; rfl)
      (by
        intro value
        change
          (rationalVectorEncoding P.dimension).encode
              ((rationalVectorNegation P.dimension).run
                (P.coordinates value)) =
            (rationalVectorEncoding P.dimension).encode
              (P.coordinates (-value))
        rw [P.coordinates_neg_eq]
        congr 1)
      (rationalVectorNegation P.dimension).outputSize
  polytime :=
    PolytimeComputable.transport_encoding
      P.coordinates (fun value => -value)
      (by intro value; rfl)
      (by
        intro value
        change
          (rationalVectorEncoding P.dimension).encode
              ((rationalVectorNegation P.dimension).run
                (P.coordinates value)) =
            (rationalVectorEncoding P.dimension).encode
              (P.coordinates (-value))
        rw [P.coordinates_neg_eq]
        congr 1)
      (rationalVectorNegation P.dimension).polytime

@[simp] theorem Presentation.negationProgram_run
    {d : ℕ} (P : Presentation d)
    (value : P.K) :
    P.negationProgram.run value = -value :=
  rfl

/-- Presented-field subtraction is addition after negating the second
input. -/
noncomputable def Presentation.subtractionProgram
    {d : ℕ} (P : Presentation d) :
    Program (P.K × P.K) P.K
      (prodBitEncoding P.bitEncoding P.bitEncoding)
      P.bitEncoding := by
  let first := projectFirst P.bitEncoding P.bitEncoding
  let second := projectSecond P.bitEncoding P.bitEncoding
  exact
    (P.additionProgram.comp
      (first.fanout
        (P.negationProgram.comp second))).transport
          (fun input => input.1 - input.2)
          (by rintro ⟨left, right⟩;
              simp [first, second, sub_eq_add_neg])

@[simp] theorem Presentation.subtractionProgram_run
    {d : ℕ} (P : Presentation d)
    (left right : P.K) :
    P.subtractionProgram.run (left, right) =
      left - right :=
  rfl

end Undec.Core.Holant.Statement
