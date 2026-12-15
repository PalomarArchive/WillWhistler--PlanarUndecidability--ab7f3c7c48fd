module

public import Undec.Core.Holant.Bridge.ChallengeArithmeticEncoding
public import Undec.Core.Holant.Complexity.Structured.ProductRouting
public import Undec.Core.Holant.Statement.FieldInverseProgram
public import Mathlib.Tactic

/-!
# Field arithmetic across the value-encoding boundary

The arithmetic programs use canonical rational-coordinate bits, while the
challenge uses fixed three-bit encodings of its alphabet. This module
packages the two polynomial-time word translations as a reusable interface.
The proved size comparisons and structured-program composition then transfer
every fixed-field arithmetic circuit to the challenge representation,
including binary operations. `ChallengeValueMachine` constructs both
translations for every fixed presentation.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

/-- The two concrete word-translation obligations between the challenge's
bitized value code and the rational-coordinate code. Each field value is
unchanged by either translation. -/
structure ValueEncodingAdapters {d : ℕ}
    (P : Presentation d) : Prop where
  toCoordinates :
    PolytimeComputable
      (valueBitEncoding P) P.bitEncoding id
  toStatement :
    PolytimeComputable
      P.bitEncoding (valueBitEncoding P) id

/-- The statement-to-coordinate translator has linearly bounded output. -/
theorem valueToCoordinates_outputSize
    {d : ℕ} (P : Presentation d) :
    PolynomialOutputSize
      (valueBitEncoding P) P.bitEncoding id := by
  refine ⟨4, 1, ?_⟩
  intro value
  have h :=
    coordinateRatBitEncoding_size_le_four_valueBitEncoding_size
      P value
  rw [coordinateRatBitEncoding_eq_bitEncoding] at h
  simpa only [id_eq, pow_one] using
    h.trans (by omega)

/-- The coordinate-to-statement translator also has linearly bounded
output. -/
theorem coordinatesToValue_outputSize
    {d : ℕ} (P : Presentation d) :
    PolynomialOutputSize
      P.bitEncoding (valueBitEncoding P) id := by
  refine ⟨12, 1, ?_⟩
  intro value
  have h :=
    valueBitEncoding_size_le_twelve_coordinateRatBitEncoding_size
      P value
  rw [coordinateRatBitEncoding_eq_bitEncoding] at h
  simpa only [id_eq, pow_one] using
    h.trans (by omega)

/-- Package a statement-to-coordinate TM2 with its already proved size
certificate. -/
noncomputable def ValueEncodingAdapters.toCoordinatesProgram
    {d : ℕ} {P : Presentation d}
    (adapters : ValueEncodingAdapters P) :
    Program P.K P.K
      (valueBitEncoding P) P.bitEncoding where
  run := id
  outputSize := valueToCoordinates_outputSize P
  polytime := adapters.toCoordinates

/-- Package a coordinate-to-statement TM2 with its size certificate. -/
noncomputable def ValueEncodingAdapters.toStatementProgram
    {d : ℕ} {P : Presentation d}
    (adapters : ValueEncodingAdapters P) :
    Program P.K P.K
      P.bitEncoding (valueBitEncoding P) where
  run := id
  outputSize := coordinatesToValue_outputSize P
  polytime := adapters.toStatement

/-- Transport any unary fixed-field program across both representations. -/
noncomputable def ValueEncodingAdapters.transferUnary
    {d : ℕ} {P : Presentation d}
    (adapters : ValueEncodingAdapters P)
    (internal : Program P.K P.K
      P.bitEncoding P.bitEncoding) :
    Program P.K P.K
      (valueBitEncoding P) (valueBitEncoding P) :=
  ((adapters.toStatementProgram.comp internal).comp
    adapters.toCoordinatesProgram).transport
      internal.run (by intro value; rfl)

@[simp] theorem ValueEncodingAdapters.transferUnary_run
    {d : ℕ} {P : Presentation d}
    (adapters : ValueEncodingAdapters P)
    (internal : Program P.K P.K
      P.bitEncoding P.bitEncoding)
    (value : P.K) :
    (adapters.transferUnary internal).run value =
      internal.run value :=
  rfl

/-- Transport any binary fixed-field program, translating both inputs
before its coordinate circuit and the result afterwards. -/
noncomputable def ValueEncodingAdapters.transferBinary
    {d : ℕ} {P : Presentation d}
    (adapters : ValueEncodingAdapters P)
    (internal : Program (P.K × P.K) P.K
      (prodBitEncoding P.bitEncoding P.bitEncoding)
      P.bitEncoding) :
    Program (P.K × P.K) P.K
      (prodBitEncoding (valueBitEncoding P)
        (valueBitEncoding P))
      (valueBitEncoding P) :=
  ((adapters.toStatementProgram.comp internal).comp
    (adapters.toCoordinatesProgram.parallel
      adapters.toCoordinatesProgram)).transport
        internal.run (by rintro ⟨left, right⟩; rfl)

@[simp] theorem ValueEncodingAdapters.transferBinary_run
    {d : ℕ} {P : Presentation d}
    (adapters : ValueEncodingAdapters P)
    (internal : Program (P.K × P.K) P.K
      (prodBitEncoding P.bitEncoding P.bitEncoding)
      P.bitEncoding)
    (left right : P.K) :
    (adapters.transferBinary internal).run
        (left, right) = internal.run (left, right) :=
  rfl

/-- Fixed-field addition after translating the challenge value words. -/
noncomputable def ValueEncodingAdapters.additionProgram
    {d : ℕ} {P : Presentation d}
    (adapters : ValueEncodingAdapters P) :
    Program (P.K × P.K) P.K
      (prodBitEncoding (valueBitEncoding P)
        (valueBitEncoding P))
      (valueBitEncoding P) :=
  adapters.transferBinary P.additionProgram

@[simp] theorem ValueEncodingAdapters.additionProgram_run
    {d : ℕ} {P : Presentation d}
    (adapters : ValueEncodingAdapters P)
    (left right : P.K) :
    adapters.additionProgram.run (left, right) =
      left + right :=
  rfl

/-- Fixed-field negation after translating the challenge value word. -/
noncomputable def ValueEncodingAdapters.negationProgram
    {d : ℕ} {P : Presentation d}
    (adapters : ValueEncodingAdapters P) :
    Program P.K P.K
      (valueBitEncoding P) (valueBitEncoding P) :=
  adapters.transferUnary P.negationProgram

@[simp] theorem ValueEncodingAdapters.negationProgram_run
    {d : ℕ} {P : Presentation d}
    (adapters : ValueEncodingAdapters P)
    (value : P.K) :
    adapters.negationProgram.run value = -value :=
  rfl

/-- Fixed-field subtraction after translating the challenge value words. -/
noncomputable def ValueEncodingAdapters.subtractionProgram
    {d : ℕ} {P : Presentation d}
    (adapters : ValueEncodingAdapters P) :
    Program (P.K × P.K) P.K
      (prodBitEncoding (valueBitEncoding P)
        (valueBitEncoding P))
      (valueBitEncoding P) :=
  adapters.transferBinary P.subtractionProgram

@[simp] theorem ValueEncodingAdapters.subtractionProgram_run
    {d : ℕ} {P : Presentation d}
    (adapters : ValueEncodingAdapters P)
    (left right : P.K) :
    adapters.subtractionProgram.run (left, right) =
      left - right :=
  rfl

/-- Fixed-field multiplication after translating the challenge value
words. -/
noncomputable def ValueEncodingAdapters.multiplicationProgram
    {d : ℕ} {P : Presentation d}
    (adapters : ValueEncodingAdapters P) :
    Program (P.K × P.K) P.K
      (prodBitEncoding (valueBitEncoding P)
        (valueBitEncoding P))
      (valueBitEncoding P) :=
  adapters.transferBinary P.multiplicationProgram

@[simp] theorem ValueEncodingAdapters.multiplicationProgram_run
    {d : ℕ} {P : Presentation d}
    (adapters : ValueEncodingAdapters P)
    (left right : P.K) :
    adapters.multiplicationProgram.run (left, right) =
      left * right :=
  rfl

/-- With the two translation machines, inversion uses the challenge's
fixed-width bitized value encoding. -/
noncomputable def ValueEncodingAdapters.inverseProgram
    {d : ℕ} {P : Presentation d}
    (adapters : ValueEncodingAdapters P) :
    Program P.K P.K
      (valueBitEncoding P) (valueBitEncoding P) :=
  adapters.transferUnary P.inverseProgram

@[simp] theorem ValueEncodingAdapters.inverseProgram_run
    {d : ℕ} {P : Presentation d}
    (adapters : ValueEncodingAdapters P)
    (value : P.K) :
    adapters.inverseProgram.run value = value⁻¹ :=
  rfl

/-- With the same two translators, exact division uses the challenge's
fixed-width bitized value encoding. -/
noncomputable def ValueEncodingAdapters.divisionProgram
    {d : ℕ} {P : Presentation d}
    (adapters : ValueEncodingAdapters P) :
    Program (P.K × P.K) P.K
      (prodBitEncoding (valueBitEncoding P)
        (valueBitEncoding P))
      (valueBitEncoding P) :=
  adapters.transferBinary P.divisionProgram

@[simp] theorem ValueEncodingAdapters.divisionProgram_run
    {d : ℕ} {P : Presentation d}
    (adapters : ValueEncodingAdapters P)
    (left right : P.K) :
    adapters.divisionProgram.run (left, right) =
      left / right :=
  rfl

end Undec.Core.Holant.Bridge
