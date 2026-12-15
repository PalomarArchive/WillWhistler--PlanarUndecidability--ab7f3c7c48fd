module

public import Undec.Core.Holant.Statement.FieldInverseProgram
public import Undec.Core.Holant.Statement.CoefficientChange

/-!
# Exact coordinate change between fixed coefficient fields

An algebra equivalence between two presented number fields acts by a
fixed rational matrix on their chosen coordinate vectors. Its entries
are constants of the two presentations, so every output coordinate is
a fixed rational arithmetic circuit. This module compiles that circuit
to the standard TM2 program model.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

variable {d : ℕ}

/-- One entry of the rational matrix of an algebra equivalence. -/
noncomputable def coefficientChangeEntry
    (P Q : Presentation d)
    (equiv : P.K ≃ₐ[ℚ] Q.K)
    (row : Fin Q.dimension)
    (column : Fin P.dimension) : ℚ :=
  Q.coordinates (equiv (P.basisVector column)) row

/-- The algebra equivalence is the fixed linear coordinate action
induced by its values on the source rational basis. -/
theorem coordinates_algEquiv
    (P Q : Presentation d)
    (equiv : P.K ≃ₐ[ℚ] Q.K)
    (value : P.K)
    (row : Fin Q.dimension) :
    Q.coordinates (equiv value) row =
      ∑ column : Fin P.dimension,
        P.coordinates value column *
          coefficientChangeEntry P Q equiv row column := by
  let basis := Module.Basis.ofEquivFun P.coordinates
  have hdecomp :
      value = ∑ column : Fin P.dimension,
        P.coordinates value column •
          P.basisVector column := by
    simpa [basis, Presentation.basisVector] using
      (basis.sum_repr value).symm
  conv_lhs => rw [hdecomp]
  simp [coefficientChangeEntry, map_sum, map_smul,
    Finset.sum_apply, smul_eq_mul]

/-- One fixed rational matrix-entry product as a standard program. -/
noncomputable def coefficientChangeTermProgram
    (P Q : Presentation d)
    (equiv : P.K ≃ₐ[ℚ] Q.K)
    (row : Fin Q.dimension)
    (column : Fin P.dimension) :
    Program P.K ℚ P.bitEncoding ratBitEncoding :=
  (rationalMultiplication.comp
    ((P.coordinateReadProgram column).fanout
      (constant P.bitEncoding ratBitEncoding
        (coefficientChangeEntry P Q equiv row column)))).transport
      (fun value =>
        P.coordinates value column *
          coefficientChangeEntry P Q equiv row column)
      (by intro value; rfl)

@[simp] theorem coefficientChangeTermProgram_run
    (P Q : Presentation d)
    (equiv : P.K ≃ₐ[ℚ] Q.K)
    (row : Fin Q.dimension)
    (column : Fin P.dimension)
    (value : P.K) :
    (coefficientChangeTermProgram P Q equiv row column).run value =
      P.coordinates value column *
        coefficientChangeEntry P Q equiv row column :=
  rfl

/-- Every target coordinate is a fixed finite rational sum. -/
noncomputable def coefficientChangeCoordinateProgram
    (P Q : Presentation d)
    (equiv : P.K ≃ₐ[ℚ] Q.K)
    (row : Fin Q.dimension) :
    Program P.K ℚ P.bitEncoding ratBitEncoding :=
  (sumFixedFinsetPrograms P.bitEncoding Finset.univ
    (coefficientChangeTermProgram P Q equiv row)).transport
      (fun value => Q.coordinates (equiv value) row)
      (by
        intro value
        simp only [sumFixedFinsetPrograms_run,
          coefficientChangeTermProgram_run]
        exact (coordinates_algEquiv P Q equiv value row).symm)

@[simp] theorem coefficientChangeCoordinateProgram_run
    (P Q : Presentation d)
    (equiv : P.K ≃ₐ[ℚ] Q.K)
    (row : Fin Q.dimension)
    (value : P.K) :
    (coefficientChangeCoordinateProgram P Q equiv row).run value =
      Q.coordinates (equiv value) row :=
  rfl

/-- Fixed-presentation algebra equivalences are polynomial-time exact
converters under the rational-coordinate bit encodings. -/
noncomputable def coefficientChangeProgram
    (P Q : Presentation d)
    (equiv : P.K ≃ₐ[ℚ] Q.K) :
    Program P.K Q.K P.bitEncoding Q.bitEncoding := by
  let raw := vectorFixedRationalPrograms
    P.bitEncoding Q.dimension
      (coefficientChangeCoordinateProgram P Q equiv)
  exact {
    run := equiv
    outputSize := PolynomialOutputSize.transport_encoding
      (id : P.K → P.K) equiv
      (by intro value; rfl)
      (by
        intro value
        change
          (rationalVectorEncoding Q.dimension).encode
            (raw.run value) =
          (rationalVectorEncoding Q.dimension).encode
            (Q.coordinates (equiv value))
        congr 1)
      raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      (id : P.K → P.K) equiv
      (by intro value; rfl)
      (by
        intro value
        change
          (rationalVectorEncoding Q.dimension).encode
            (raw.run value) =
          (rationalVectorEncoding Q.dimension).encode
            (Q.coordinates (equiv value))
        congr 1)
      raw.polytime
  }

@[simp] theorem coefficientChangeProgram_run
    (P Q : Presentation d)
    (equiv : P.K ≃ₐ[ℚ] Q.K)
    (value : P.K) :
    (coefficientChangeProgram P Q equiv).run value = equiv value :=
  rfl

/-- A palette transported through an algebra equivalence admits exactly
the same raw planar codes. The proof fields are erased from encoding. -/
noncomputable def coefficientChangePlaneInputEquiv
    (P Q : Presentation d)
    (equiv : P.K ≃ₐ[ℚ] Q.K)
    (hpalette : Q.palette =
      P.palette.map equiv.toRingEquiv.toRingHom) :
    PlaneInput P ≃ PlaneInput Q where
  toFun input :=
    ⟨input.val,
      (by
        rw [hpalette]
        exact
          (wellFormed_map_iff equiv.toRingEquiv.toRingHom
            P.palette input.val).mpr input.property.1),
      input.property.2⟩
  invFun input :=
    ⟨input.val,
      (by
        have hwell : input.val.WellFormed
            (P.palette.map equiv.toRingEquiv.toRingHom) := by
          simpa only [hpalette] using input.property.1
        exact
          (wellFormed_map_iff equiv.toRingEquiv.toRingHom
            P.palette input.val).mp hwell),
      input.property.2⟩
  left_inv input := by
    apply Subtype.ext
    rfl
  right_inv input := by
    apply Subtype.ext
    rfl

/-- The target field value is the algebra-equivalence image of the
source field value on the corresponding planar input. -/
theorem holant_coefficientChange
    (P Q : Presentation d)
    (equiv : P.K ≃ₐ[ℚ] Q.K)
    (hpalette : Q.palette =
      P.palette.map equiv.toRingEquiv.toRingHom)
    (code : RawCode) :
    holant Q.palette code = equiv (holant P.palette code) := by
  rw [hpalette]
  exact holant_map equiv.toRingEquiv.toRingHom P.palette code

/-- The palette relation reverses through the inverse algebra
equivalence. -/
theorem palette_map_algEquiv_symm
    (P Q : Presentation d)
    (equiv : P.K ≃ₐ[ℚ] Q.K)
    (hpalette : Q.palette =
      P.palette.map equiv.toRingEquiv.toRingHom) :
    P.palette =
      Q.palette.map equiv.symm.toRingEquiv.toRingHom := by
  have hsig (signature : Signature P.K d) :
      Signature.map equiv.symm.toRingEquiv.toRingHom
        (Signature.map equiv.toRingEquiv.toRingHom signature) =
        signature := by
    cases signature with
    | mk arity table =>
        simp [Signature.map]
  have hlist (signatures : List (Signature P.K d)) :
      signatures =
        (signatures.map
          (Signature.map equiv.toRingEquiv.toRingHom)).map
          (Signature.map
            equiv.symm.toRingEquiv.toRingHom) := by
    induction signatures with
    | nil => rfl
    | cons signature rest ih =>
        simp only [List.map_cons]
        rw [hsig signature, ← ih]
  rw [hpalette]
  cases P.palette with
  | mk left right =>
      exact congrArg₂ Palette.mk (hlist left) (hlist right)

@[simp] theorem encodePlaneInput_coefficientChange
    (P Q : Presentation d)
    (equiv : P.K ≃ₐ[ℚ] Q.K)
    (hpalette : Q.palette =
      P.palette.map equiv.toRingEquiv.toRingHom)
    (input : PlaneInput P) :
    encodePlaneInput Q
        (coefficientChangePlaneInputEquiv P Q equiv hpalette input) =
      encodePlaneInput P input :=
  rfl

end Undec.Core.Holant.Statement
