module

public import Undec.Core.Holant.Bridge.GadgetFinalQueryMachine
public import Undec.Core.Holant.Bridge.ChallengeClosedOfficialEncoding

/-!
# Canonical closed host for an extended-palette challenge query

The official challenge input has a polynomial-time closed-code constructor.
Its canonical shape has zero free circles and its diagram value is exactly
the challenge Holant value. This is the input class on which the eventual
circle-factor recovery has polynomial output size.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

variable {d : ℕ} (P : Presentation d)
variable (newLeft newRight : List (Statement.Signature P.K d))

/-- Canonical closed, planar, bipartite code of one extended-palette
challenge instance. -/
def canonicalExtendedHost
    (input : PlaneInput (P.extend newLeft newRight)) :
    ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight) :=
  ⟨closedLabelledPlaneInput (P.extend newLeft newRight) input,
    closedLabelledPlaneInput_palettePlaneCode
      (P.extend newLeft newRight) input,
    rfl⟩

/-- A canonical challenge input has no free-circle counter. -/
@[simp]
theorem canonicalExtendedHost_circles
    (input : PlaneInput (P.extend newLeft newRight)) :
    (canonicalExtendedHost P newLeft newRight
      input).code.shape.circles = 0 :=
  rfl

/-- The existing closed-constructor TM2 produces the canonical certified
extended-palette host with the same raw-backed code bytes. -/
noncomputable def canonicalExtendedHostProgram :
    Program
      (PlaneInput (P.extend newLeft newRight))
      (ClosedPalettePlaneCode
        (P.palette.extend newLeft newRight))
      (planeInputBitEncoding (P.extend newLeft newRight))
      (closedPalettePlaneCodeBitEncoding
        (P.palette.extend newLeft newRight)) := by
  let extended := P.extend newLeft newRight
  let raw : Program (PlaneInput extended)
      (Undec.Core.Holant.Diagram.LabelledCode (fun _ => Bool × ℕ))
      (planeInputBitEncoding extended)
      closedLabelledRawBackedBitEncoding :=
    { run := closedLabelledPlaneInput extended
      outputSize := closedPlaneInput_polynomialOutputSize_rawBacked
        extended
      polytime :=
        ClosedOfficialEncoding.closedLabelledPlaneInput_polytime
          extended }
  let function := canonicalExtendedHost P newLeft newRight
  refine {
    run := function
    outputSize := ?_
    polytime := ?_
  }
  · exact PolynomialOutputSize.transport_encoding
      id function (fun _ => rfl) (fun _ => rfl) raw.outputSize
  · apply PolytimeComputable.transport_encoding
      (inputMap := id) (function := function)
      (raw := raw.polytime)
    · intro input
      rfl
    · intro input
      rfl

/-- The canonical host's diagram value is exactly the official challenge
value, since no free circles were added by the constructor. -/
theorem canonicalExtendedHost_diagramValue
    (input : PlaneInput (P.extend newLeft newRight)) :
    (canonicalExtendedHost P newLeft newRight input).diagramValue =
      planarHolantTarget (P.extend newLeft newRight) input := by
  have h := closedLabelledPlaneInput_evaluate
    (P.extend newLeft newRight) input
  change ((closedLabelledPlaneInput
    (P.extend newLeft newRight) input).denote
      (closedLabelledPlaneInput_wellFormed
        (P.extend newLeft newRight) input)
      (closedPaletteSignature
        (P.palette.extend newLeft newRight))).evaluate Fin.elim0 =
      holant (P.palette.extend newLeft newRight) input.val at h
  unfold canonicalExtendedHost ClosedPalettePlaneCode.diagramValue
    planarHolantTarget
  change ((closedLabelledPlaneInput
    (P.extend newLeft newRight) input).denote
      (closedLabelledPlaneInput_wellFormed
        (P.extend newLeft newRight) input)
      (closedPaletteSignature
        (P.palette.extend newLeft newRight))).evaluate
          (fun boundary : Fin 0 =>
            Fin.elim0 (Fin.cast (by rfl) boundary)) =
      holant (P.palette.extend newLeft newRight) input.val
  have hassign :
      ((fun boundary : Fin 0 =>
        Fin.elim0 (Fin.cast (by rfl) boundary)) : Fin 0 → Fin d) =
          (Fin.elim0 : Fin 0 → Fin d) := by
    funext boundary
    exact Fin.elim0 boundary
  rw [hassign]
  exact h

/-- The foreign-label count is paid for by the canonical raw-backed
host word, independently of the input's palette-label values. -/
theorem canonicalExtendedHost_foreignCount_le_rawBits
    (input : PlaneInput (P.extend newLeft newRight)) :
    foreignVertexCount P.palette
        (canonicalExtendedHost P newLeft newRight input).code ≤
      (closedPalettePlaneCodeBitEncoding
        (P.palette.extend newLeft newRight)).size
          (canonicalExtendedHost P newLeft newRight input) := by
  let host := canonicalExtendedHost P newLeft newRight input
  let raw := RawShapeCode.ofShapeCode host.code.shape
  have hcount := foreignVertexCount_le_vertexCount
    P.palette host.code
  have hsize : raw.TablesWellSized :=
    RawShapeCode.ofShapeCode_tablesWellSized host.code.shape
  have hvertices : host.code.shape.vertexCount ≤
      ShapeCode.rawBackedBitEncoding.size host.code.shape := by
    change raw.vertexCount ≤ RawShapeCode.bitEncoding.size raw
    exact hsize.vertexCount_le_bitSize
  have hlabel := LabelledCode.rawBackedBitEncoding_size
    closedVertexLabelEncoding host.code
  change closedLabelledRawBackedBitEncoding.size host.code =
    2 * ShapeCode.rawBackedBitEncoding.size host.code.shape + 1 +
      (finitePiBitEncoding
        (fun vertex : Fin host.code.shape.vertexCount =>
          closedVertexLabelEncoding
            (host.code.shape.arity vertex))).size
              host.code.signatureCode at hlabel
  change foreignVertexCount P.palette host.code ≤
    closedLabelledRawBackedBitEncoding.size host.code
  omega

/-- From a canonical input, the final number of free circles is at
most a fixed multiple of its raw-backed input length. -/
theorem canonicalPositiveFold_circles_le_rawBits
    (family : FixedPaletteSubstitution P newLeft newRight)
    (bound : ℕ)
    (hbound : family.StructuralBound P newLeft newRight bound)
    (input : PlaneInput (P.extend newLeft newRight))
    (hpositive : 0 < foreignVertexCount P.palette
      (canonicalExtendedHost P newLeft newRight input).code) :
    (positiveFactorFoldFinal P newLeft newRight family
      ⟨canonicalExtendedHost P newLeft newRight input,
        hpositive⟩).code.shape.circles ≤
      bound *
        (closedPalettePlaneCodeBitEncoding
          (P.palette.extend newLeft newRight)).size
            (canonicalExtendedHost P newLeft newRight input) := by
  let host := canonicalExtendedHost P newLeft newRight input
  let positive : PositiveClosedPaletteHost
      P newLeft newRight := ⟨host, hpositive⟩
  have hcircle := positiveFactorFoldOutput_circles_le
    P newLeft newRight family bound hbound positive
  have hzero := canonicalExtendedHost_circles
    P newLeft newRight input
  have hforeign := canonicalExtendedHost_foreignCount_le_rawBits
    P newLeft newRight input
  change host.code.shape.circles = 0 at hzero
  change foreignVertexCount P.palette host.code ≤
    (closedPalettePlaneCodeBitEncoding
      (P.palette.extend newLeft newRight)).size host at hforeign
  change (positiveFactorFoldOutput P newLeft newRight family
    positive).1.2.code.shape.circles ≤
      host.code.shape.circles +
        bound * foreignVertexCount P.palette host.code at hcircle
  have hmul := Nat.mul_le_mul_left bound hforeign
  change (positiveFactorFoldOutput P newLeft newRight family
    positive).1.2.code.shape.circles ≤
      bound * (closedPalettePlaneCodeBitEncoding
        (P.palette.extend newLeft newRight)).size host
  omega

end Undec.Core.Holant.Bridge
