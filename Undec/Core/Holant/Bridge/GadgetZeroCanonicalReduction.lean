module

public import Undec.Core.Holant.Bridge.GadgetPositiveCanonicalReduction
public import Undec.Core.Holant.Bridge.SharedCoreExamples

/-!
# Zero-foreign canonical input branch

When the canonical challenge code contains no adjoined label, it already
has source-palette support. Reinterpreting the same raw-backed bytes and
running the existing official recovery TM2 yields one source-palette
query with coefficient one. The empty challenge instance inhabits this
branch and will also supply a fixed fallback for total branching.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Encoding

variable {d : ℕ} (P : Presentation d)
variable (newLeft newRight : List (Statement.Signature P.K d))

abbrev ZeroCanonicalInput :=
  {input : PlaneInput (P.extend newLeft newRight) //
    foreignVertexCount P.palette
      (canonicalExtendedHost P newLeft newRight input).code = 0}

noncomputable def zeroCanonicalInputBitEncoding :
    BitEncoding (ZeroCanonicalInput P newLeft newRight) :=
  (planeInputBitEncoding (P.extend newLeft newRight)).restrict
    (fun input => foreignVertexCount P.palette
      (canonicalExtendedHost P newLeft newRight input).code = 0)

/-- The extended code is already a source-palette code. -/
def zeroCanonicalBaseHost
    (input : ZeroCanonicalInput P newLeft newRight) :
    ClosedPalettePlaneCode P.palette :=
  (canonicalExtendedHost P newLeft newRight input.val).baseOfZeroForeign
    P newLeft newRight input.property

def zeroCanonicalSourceCode
    (input : ZeroCanonicalInput P newLeft newRight) :
    ClosedPaletteCode P :=
  let host := zeroCanonicalBaseHost P newLeft newRight input
  ⟨host.code, host.plane, host.closed⟩

/-- Costed reinterpretation of a zero-foreign canonical host. -/
noncomputable def zeroCanonicalSourceCodeProgram :
    Program (ZeroCanonicalInput P newLeft newRight)
      (ClosedPaletteCode P)
      (zeroCanonicalInputBitEncoding P newLeft newRight)
      (closedPaletteCodeRawBackedBitEncoding P) := by
  let raw := canonicalExtendedHostProgram P newLeft newRight
  let function := zeroCanonicalSourceCode P newLeft newRight
  refine {
    run := function
    outputSize := ?_
    polytime := ?_
  }
  · exact PolynomialOutputSize.transport_encoding
      Subtype.val function (fun _ => rfl) (fun _ => rfl)
      raw.outputSize
  · exact PolytimeComputable.transport_encoding
      Subtype.val function (fun _ => rfl) (fun _ => rfl)
      raw.polytime

/-- One official source-palette query with no scalar correction. -/
noncomputable def zeroCanonicalQueryProgram :
    Program (ZeroCanonicalInput P newLeft newRight)
      (PlaneInput P)
      (zeroCanonicalInputBitEncoding P newLeft newRight)
      (planeInputBitEncoding P) :=
  (recoverClosedPaletteInputOfficialProgram P).comp
    (zeroCanonicalSourceCodeProgram P newLeft newRight)

@[simp]
theorem zeroCanonicalQueryProgram_run
    (input : ZeroCanonicalInput P newLeft newRight) :
    (zeroCanonicalQueryProgram P newLeft newRight).run input =
      (zeroCanonicalBaseHost P newLeft newRight input).recoveredInput P :=
  rfl

noncomputable def zeroCanonicalQueryCoefficientProgram :
    Program (ZeroCanonicalInput P newLeft newRight)
      (PlaneInput P × P.K)
      (zeroCanonicalInputBitEncoding P newLeft newRight)
      (prodBitEncoding (planeInputBitEncoding P)
        (valueBitEncoding P)) :=
  (zeroCanonicalQueryProgram P newLeft newRight).fanout
    (constant (zeroCanonicalInputBitEncoding P newLeft newRight)
      (valueBitEncoding P) 1)

/-- Exact challenge-value equation for the zero-foreign branch. -/
theorem zeroCanonicalQueryCoefficientProgram_value
    (input : ZeroCanonicalInput P newLeft newRight) :
    holant (P.palette.extend newLeft newRight) input.val.val =
      ((zeroCanonicalQueryCoefficientProgram
        P newLeft newRight).run input).2 *
        planarHolantTarget P
          ((zeroCanonicalQueryCoefficientProgram
            P newLeft newRight).run input).1 := by
  let host := canonicalExtendedHost P newLeft newRight input.val
  let base := zeroCanonicalBaseHost P newLeft newRight input
  have hcanonical := canonicalExtendedHost_diagramValue
    P newLeft newRight input.val
  have hbase := host.baseOfZeroForeign_diagramValue
    P newLeft newRight input.property
  have hquery := base.diagramValue_eq_recoveredInput P
  have hcircles := canonicalExtendedHost_circles
    P newLeft newRight input.val
  change host.diagramValue =
    holant (P.palette.extend newLeft newRight) input.val.val
    at hcanonical
  change base.diagramValue = host.diagramValue at hbase
  change base.code.shape.circles = 0 at hcircles
  change holant (P.palette.extend newLeft newRight) input.val.val =
    1 * planarHolantTarget P (base.recoveredInput P)
  rw [one_mul]
  calc
    _ = host.diagramValue := hcanonical.symm
    _ = base.diagramValue := hbase.symm
    _ = (d : P.K) ^ base.code.shape.circles *
          planarHolantTarget P (base.recoveredInput P) := hquery
    _ = planarHolantTarget P (base.recoveredInput P) := by
      rw [hcircles]
      simp

/-- Fixed zero-foreign fallback for total branching. -/
def emptyZeroCanonicalInput : ZeroCanonicalInput P newLeft newRight := by
  let input : PlaneInput (P.extend newLeft newRight) :=
    ⟨emptyCode,
      emptyCode_wellFormed
        (P.palette.extend newLeft newRight),
      emptyCode_isPlane⟩
  refine ⟨input, ?_⟩
  let code := (canonicalExtendedHost P newLeft newRight input).code
  have hv : code.shape.vertexCount = 0 := rfl
  have hlength := encodedPaletteLabels_length code
  rw [hv] at hlength
  have hempty : encodedPaletteLabels code = [] :=
    List.length_eq_zero_iff.mp hlength
  change foreignVertexCount P.palette code = 0
  simp [foreignVertexCount, hempty]

end Undec.Core.Holant.Bridge
