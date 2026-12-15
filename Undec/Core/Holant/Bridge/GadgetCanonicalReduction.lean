module

public import Undec.Core.Holant.Bridge.GadgetCanonicalBranchMachine

/-!
# Total one-query gadget substitution on challenge inputs

For a fixed certified family realizing every adjoined signature, one
polynomial-time standard TM2 produces a source-palette planar query and
an exact coefficient. The code handles both positive and zero foreign
counts and also the case where no positive input is possible.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

variable {d : ℕ} (P : Presentation d)
variable (newLeft newRight : List (Statement.Signature P.K d))
variable (family : FixedPaletteSubstitution P newLeft newRight)

local notation:max "inputEncoding" P:arg newLeft:arg newRight:arg =>
  planeInputBitEncoding (Presentation.extend P newLeft newRight)

local notation:max "outputEncoding" P:arg =>
  prodBitEncoding (planeInputBitEncoding P) (valueBitEncoding P)

/-- Run both certified circuits on valid inputs, then select the
appropriate result using the physical foreign-presence bit. -/
noncomputable def gadgetSubstitutionWithAnchorProgram
    (bound : ℕ)
    (anchor : PositiveCanonicalInput P newLeft newRight) :
    Program (PlaneInput (P.extend newLeft newRight))
      (PlaneInput P × P.K)
      (inputEncoding P newLeft newRight)
      (outputEncoding P) :=
  (selectByBool (outputEncoding P)).comp
    ((canonicalForeignPresentProgram P newLeft newRight).fanout
      (((positiveCanonicalQueryCoefficientProgram
        P newLeft newRight family bound).comp
          (choosePositiveCanonicalInputProgram
            P newLeft newRight anchor)).fanout
        ((zeroCanonicalQueryCoefficientProgram P newLeft newRight).comp
          (chooseZeroCanonicalInputProgram P newLeft newRight))))

private theorem gadgetSubstitutionWithAnchorProgram_positive
    (bound : ℕ)
    (anchor : PositiveCanonicalInput P newLeft newRight)
    (input : PlaneInput (P.extend newLeft newRight))
    (hpositive : 0 < foreignVertexCount P.palette
      (canonicalExtendedHost P newLeft newRight input).code) :
    (gadgetSubstitutionWithAnchorProgram
      P newLeft newRight family bound anchor).run input =
        (positiveCanonicalQueryCoefficientProgram
          P newLeft newRight family bound).run ⟨input, hpositive⟩ := by
  have hchoose :
      choosePositiveCanonicalInput P newLeft newRight anchor input =
        ⟨input, hpositive⟩ := by
    apply Subtype.ext
    simp [hpositive]
  simp [gadgetSubstitutionWithAnchorProgram, hpositive]
  change (positiveCanonicalQueryCoefficientProgram
      P newLeft newRight family bound).run
        (choosePositiveCanonicalInput
          P newLeft newRight anchor input) = _
  rw [hchoose]

private theorem gadgetSubstitutionWithAnchorProgram_zero
    (bound : ℕ)
    (anchor : PositiveCanonicalInput P newLeft newRight)
    (input : PlaneInput (P.extend newLeft newRight))
    (hzero : foreignVertexCount P.palette
      (canonicalExtendedHost P newLeft newRight input).code = 0) :
    (gadgetSubstitutionWithAnchorProgram
      P newLeft newRight family bound anchor).run input =
        (zeroCanonicalQueryCoefficientProgram
          P newLeft newRight).run ⟨input, hzero⟩ := by
  have hchoose :
      chooseZeroCanonicalInput P newLeft newRight input =
        ⟨input, hzero⟩ := by
    apply Subtype.ext
    simp [hzero]
  simp [gadgetSubstitutionWithAnchorProgram, hzero]
  change (zeroCanonicalQueryCoefficientProgram
      P newLeft newRight).run
        (chooseZeroCanonicalInput P newLeft newRight input) = _
  rw [hchoose]

/-- Exact one-query equation when a positive fallback exists. -/
theorem gadgetSubstitutionWithAnchorProgram_value
    (bound : ℕ)
    (hbound : family.StructuralBound P newLeft newRight bound)
    (anchor : PositiveCanonicalInput P newLeft newRight)
    (input : PlaneInput (P.extend newLeft newRight)) :
    holant (P.palette.extend newLeft newRight) input.val =
      ((gadgetSubstitutionWithAnchorProgram
        P newLeft newRight family bound anchor).run input).2 *
        planarHolantTarget P
          ((gadgetSubstitutionWithAnchorProgram
            P newLeft newRight family bound anchor).run input).1 := by
  by_cases hpositive : 0 < foreignVertexCount P.palette
      (canonicalExtendedHost P newLeft newRight input).code
  · rw [gadgetSubstitutionWithAnchorProgram_positive
      P newLeft newRight family bound anchor input hpositive]
    exact positiveCanonicalQueryCoefficientProgram_value
      P newLeft newRight family bound hbound ⟨input, hpositive⟩
  · have hzero : foreignVertexCount P.palette
        (canonicalExtendedHost P newLeft newRight input).code = 0 := by
      omega
    rw [gadgetSubstitutionWithAnchorProgram_zero
      P newLeft newRight family bound anchor input hzero]
    exact zeroCanonicalQueryCoefficientProgram_value
      P newLeft newRight ⟨input, hzero⟩

/-- If no input can contain an adjoined label, the zero branch alone is
the complete reduction. -/
noncomputable def gadgetSubstitutionZeroOnlyProgram
    (hnone : ¬ Nonempty (PositiveCanonicalInput P newLeft newRight)) :
    Program (PlaneInput (P.extend newLeft newRight))
      (PlaneInput P × P.K)
      (inputEncoding P newLeft newRight)
      (outputEncoding P) :=
  (zeroCanonicalQueryCoefficientProgram P newLeft newRight).comp
    (zeroCanonicalInputOfNoPositiveProgram
      P newLeft newRight hnone)

theorem gadgetSubstitutionZeroOnlyProgram_value
    (hnone : ¬ Nonempty (PositiveCanonicalInput P newLeft newRight))
    (input : PlaneInput (P.extend newLeft newRight)) :
    holant (P.palette.extend newLeft newRight) input.val =
      ((gadgetSubstitutionZeroOnlyProgram
        P newLeft newRight hnone).run input).2 *
        planarHolantTarget P
          ((gadgetSubstitutionZeroOnlyProgram
            P newLeft newRight hnone).run input).1 := by
  exact zeroCanonicalQueryCoefficientProgram_value
    P newLeft newRight
      (zeroCanonicalInputOfNoPositive P newLeft newRight hnone input)

/-- Total costed one-query substitution for an arbitrary fixed certified
family of source-palette realizations. -/
noncomputable def gadgetSubstitutionProgram :
    Program (PlaneInput (P.extend newLeft newRight))
      (PlaneInput P × P.K)
      (inputEncoding P newLeft newRight)
      (outputEncoding P) := by
  classical
  exact if hpositive : Nonempty
      (PositiveCanonicalInput P newLeft newRight) then
    gadgetSubstitutionWithAnchorProgram
      P newLeft newRight family
        (Classical.choose (family.exists_structuralBound
          P newLeft newRight)) (Classical.choice hpositive)
  else
    gadgetSubstitutionZeroOnlyProgram
      P newLeft newRight hpositive

/-- The program's coefficient and query recover the official extended
palette Holant value on every planar challenge instance. -/
theorem gadgetSubstitutionProgram_value
    (input : PlaneInput (P.extend newLeft newRight)) :
    holant (P.palette.extend newLeft newRight) input.val =
      ((gadgetSubstitutionProgram
        P newLeft newRight family).run input).2 *
        planarHolantTarget P
          ((gadgetSubstitutionProgram
            P newLeft newRight family).run input).1 := by
  classical
  let h := family.exists_structuralBound P newLeft newRight
  by_cases hpositive : Nonempty
      (PositiveCanonicalInput P newLeft newRight)
  · simp only [gadgetSubstitutionProgram, dite_eq_left hpositive]
    change holant (P.palette.extend newLeft newRight) input.val =
      ((gadgetSubstitutionWithAnchorProgram P newLeft newRight
        family (Classical.choose h) (Classical.choice hpositive)).run input).2 *
        planarHolantTarget P
          ((gadgetSubstitutionWithAnchorProgram P newLeft newRight
            family (Classical.choose h) (Classical.choice hpositive)).run input).1
    exact gadgetSubstitutionWithAnchorProgram_value
      P newLeft newRight family (Classical.choose h)
        (Classical.choose_spec h) (Classical.choice hpositive) input
  · simp only [gadgetSubstitutionProgram, dite_eq_right hpositive]
    change holant (P.palette.extend newLeft newRight) input.val =
      ((gadgetSubstitutionZeroOnlyProgram
        P newLeft newRight hpositive).run input).2 *
        planarHolantTarget P
          ((gadgetSubstitutionZeroOnlyProgram
            P newLeft newRight hpositive).run input).1
    exact gadgetSubstitutionZeroOnlyProgram_value
      P newLeft newRight hpositive input

end Undec.Core.Holant.Bridge
