module

public import Undec.Core.Holant.Bridge.GadgetCanonicalCirclePower

/-!
# One-query gadget substitution on positive canonical inputs

The canonical input has zero free circles. The costed gadget fold emits
one official source-palette query and its projective scalar; the costed
circle-marker product supplies the remaining domain-size power. Their
product is an exact coefficient for a one-query reduction of this
positive-foreign-label input class.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Encoding

variable {d : ℕ} (P : Presentation d)
variable (newLeft newRight : List (Statement.Signature P.K d))
variable (family : FixedPaletteSubstitution P newLeft newRight)

/-- Official source-palette query produced from a positive canonical
extended-palette challenge input. -/
noncomputable def positiveCanonicalQueryProgram :
    Program (PositiveCanonicalInput P newLeft newRight)
      (PlaneInput P)
      (positiveCanonicalInputBitEncoding P newLeft newRight)
      (planeInputBitEncoding P) :=
  (positiveFactorQueryProgram P newLeft newRight family).comp
    (positiveCanonicalHostProgram P newLeft newRight)

/-- The projective gadget scalar from that canonical input. -/
noncomputable def positiveCanonicalCorrectionProgram :
    Program (PositiveCanonicalInput P newLeft newRight) P.K
      (positiveCanonicalInputBitEncoding P newLeft newRight)
      (valueBitEncoding P) :=
  (positiveFactorProductProgram P newLeft newRight family).comp
    (positiveCanonicalHostProgram P newLeft newRight)

/-- Exact coefficient: gadget correction times final free-circle factor. -/
noncomputable def positiveCanonicalCoefficientProgram
    (bound : ℕ) :
    Program (PositiveCanonicalInput P newLeft newRight) P.K
      (positiveCanonicalInputBitEncoding P newLeft newRight)
      (valueBitEncoding P) :=
  (bitizedFieldMultiplicationProgram P).comp
    ((positiveCanonicalCorrectionProgram
      P newLeft newRight family).fanout
      (positiveCanonicalCirclePowerProgram
        P newLeft newRight family bound))

/-- One standard polynomial-time TM2 returns the target query and its
exact recovery coefficient together. -/
noncomputable def positiveCanonicalQueryCoefficientProgram
    (bound : ℕ) :
    Program (PositiveCanonicalInput P newLeft newRight)
      (PlaneInput P × P.K)
      (positiveCanonicalInputBitEncoding P newLeft newRight)
      (prodBitEncoding (planeInputBitEncoding P)
        (valueBitEncoding P)) :=
  (positiveCanonicalQueryProgram
    P newLeft newRight family).fanout
      (positiveCanonicalCoefficientProgram
        P newLeft newRight family bound)

@[simp]
theorem positiveCanonicalQueryCoefficientProgram_query
    (bound : ℕ)
    (input : PositiveCanonicalInput P newLeft newRight) :
    ((positiveCanonicalQueryCoefficientProgram
      P newLeft newRight family bound).run input).1 =
      (positiveFactorFoldFinal P newLeft newRight family
        (positiveCanonicalHost P newLeft newRight input)).recoveredInput P :=
  rfl

theorem positiveCanonicalQueryCoefficientProgram_coefficient
    (bound : ℕ)
    (hbound : family.StructuralBound P newLeft newRight bound)
    (input : PositiveCanonicalInput P newLeft newRight) :
    ((positiveCanonicalQueryCoefficientProgram
      P newLeft newRight family bound).run input).2 =
      (positiveFactorFoldOutput P newLeft newRight family
        (positiveCanonicalHost P newLeft newRight input)).2.prod *
        (d : P.K) ^
          (positiveFactorFoldFinal P newLeft newRight family
            (positiveCanonicalHost P newLeft newRight input)).code.shape.circles := by
  change (positiveCanonicalCorrectionProgram
    P newLeft newRight family).run input *
      (positiveCanonicalCirclePowerProgram
        P newLeft newRight family bound).run input = _
  rw [positiveCanonicalCirclePowerProgram_run
    P newLeft newRight family bound hbound input]
  change (positiveFactorProductProgram P newLeft newRight family).run
      (positiveCanonicalHost P newLeft newRight input) * _ = _
  rw [positiveFactorProductProgram_run]

/-- Exact challenge-value equation for the positive canonical branch. -/
theorem positiveCanonicalQueryCoefficientProgram_value
    (bound : ℕ)
    (hbound : family.StructuralBound P newLeft newRight bound)
    (input : PositiveCanonicalInput P newLeft newRight) :
    holant (P.palette.extend newLeft newRight) input.val.val =
      ((positiveCanonicalQueryCoefficientProgram
        P newLeft newRight family bound).run input).2 *
        planarHolantTarget P
          ((positiveCanonicalQueryCoefficientProgram
            P newLeft newRight family bound).run input).1 := by
  let host := positiveCanonicalHost P newLeft newRight input
  let final := positiveFactorFoldFinal
    P newLeft newRight family host
  have hcanonical := canonicalExtendedHost_diagramValue
    P newLeft newRight input.val
  have hfold := positiveFactorFoldFinal_value
    P newLeft newRight family host
  have hfinal := final.diagramValue_eq_recoveredInput P
  have hcoeff := positiveCanonicalQueryCoefficientProgram_coefficient
    P newLeft newRight family bound hbound input
  have hquery := positiveCanonicalQueryCoefficientProgram_query
    P newLeft newRight family bound input
  change host.val.diagramValue =
    holant (P.palette.extend newLeft newRight) input.val.val
    at hcanonical
  change host.val.diagramValue =
    (positiveFactorFoldOutput
      P newLeft newRight family host).2.prod * final.diagramValue
    at hfold
  change holant (P.palette.extend newLeft newRight) input.val.val =
    ((positiveCanonicalQueryCoefficientProgram
      P newLeft newRight family bound).run input).2 *
        planarHolantTarget P
          ((positiveCanonicalQueryCoefficientProgram
            P newLeft newRight family bound).run input).1
  calc
    _ = host.val.diagramValue := hcanonical.symm
    _ = (positiveFactorFoldOutput
        P newLeft newRight family host).2.prod *
          final.diagramValue := hfold
    _ = ((positiveFactorFoldOutput
        P newLeft newRight family host).2.prod *
          (d : P.K) ^ final.code.shape.circles) *
            planarHolantTarget P (final.recoveredInput P) := by
      rw [hfinal]
      ring
    _ = _ := by rw [hcoeff, hquery]

end Undec.Core.Holant.Bridge
