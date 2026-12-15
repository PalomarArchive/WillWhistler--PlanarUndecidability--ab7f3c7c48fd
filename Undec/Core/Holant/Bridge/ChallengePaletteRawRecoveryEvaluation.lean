module

public import Undec.Core.Holant.Bridge.ChallengePaletteRawRecoveryIsomorphism
public import Undec.Core.Holant.Bridge.ChallengePaletteRawRecoveryPlanarity
public import Undec.Core.Holant.Bridge.ChallengePaletteCoefficientChange
public import Undec.Core.Holant.Diagram.CodeCoefficientChange
public import Undec.Core.Holant.Statement.CoefficientChange

/-!
# Evaluation of a recovered closed RawCode

The recovered statement instance has the same Holant value as a closed
numeric code, up to one domain-size factor for each free circle. The
recovered code is also a certified planar input when the original code
has a palette and planarity certificate.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Diagram

/-- Evaluating a closed bipartite numeric code gives the Holant value of its
recovered raw code, multiplied by the free-circle factor. -/
theorem recoveredRawCode_evaluate
    {K : Type} [CommSemiring K] {d : ℕ}
    (palette : Palette K d)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code) :
    (code.denote hwell (closedPaletteSignature palette)).evaluate
        (fun boundary => Fin.elim0 (Fin.cast hclosed boundary)) =
      (d : K) ^ code.shape.circles *
        holant palette (recoverClosedRawCode code hwell hclosed hbipartite) := by
  let raw := recoverClosedRawCode code hwell hclosed hbipartite
  let hleft := recoverClosedRawCode_leftIncidence code hwell hclosed hbipartite
  let hright := recoverClosedRawCode_rightIncidence code hwell hclosed hbipartite
  let original := code.denote hwell (closedPaletteSignature palette)
  let recovered := (closedLabelledCode raw hleft hright).denote
    (closedShape_wellFormed raw hleft hright)
    (closedPaletteSignature palette)
  let boundaryAssignment : Fin code.shape.boundaryCount → Fin d :=
    fun boundary => Fin.elim0 (Fin.cast hclosed boundary)
  have hfactor :=
    HalfEdge.evaluate_eq_circleFactor original boundaryAssignment
  have hiso :=
    (recoveredRawCode_isomorphism palette code hwell hclosed
      hbipartite).evaluate_eq boundaryAssignment
  change original.withoutCircles.evaluate boundaryAssignment =
    recovered.evaluate
      (boundaryAssignment ∘
        (recoveredRawCode_isomorphism palette code hwell hclosed
          hbipartite).boundaryEquiv) at hiso
  have harg :
      (boundaryAssignment ∘
          (recoveredRawCode_isomorphism palette code hwell hclosed
            hbipartite).boundaryEquiv) =
        (fun boundary => Fin.elim0 boundary) := by
    funext boundary
    exact Fin.elim0 boundary
  have hiso' : original.withoutCircles.evaluate boundaryAssignment =
      recovered.evaluate Fin.elim0 := by
    calc
      original.withoutCircles.evaluate boundaryAssignment =
          recovered.evaluate
            (boundaryAssignment ∘
              (recoveredRawCode_isomorphism palette code hwell hclosed
                hbipartite).boundaryEquiv) := hiso
      _ = recovered.evaluate Fin.elim0 := congrArg recovered.evaluate harg
  have hraw := closedLabelled_evaluate_eq_holant palette raw
    hleft hright
  change recovered.evaluate Fin.elim0 = holant palette raw at hraw
  calc
    original.evaluate boundaryAssignment =
        (d : K) ^ code.shape.circles *
          original.withoutCircles.evaluate boundaryAssignment := hfactor
    _ = (d : K) ^ code.shape.circles * holant palette raw := by
      rw [hiso', hraw]

/-- A closed, certified palette code produces a genuine statement input. -/
def PalettePlaneCode.recoveredPlaneInput
    {d : ℕ} (P : Presentation d)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hcode : PalettePlaneCode P.palette code)
    (hclosed : code.shape.boundaryCount = 0) : PlaneInput P :=
  ⟨recoverClosedRawCode code hcode.wellFormed hclosed
      hcode.colorConsistent.2,
    PalettePlaneCode.recoveredRawCode_wellFormed
      P.palette code hcode hclosed,
    PalettePlaneCode.recoveredRawCode_isPlane
      P.palette code hcode hclosed⟩

/-- The certified recovered input carries the same value equation. -/
theorem PalettePlaneCode.recoveredPlaneInput_evaluate
    {d : ℕ} (P : Presentation d)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hcode : PalettePlaneCode P.palette code)
    (hclosed : code.shape.boundaryCount = 0) :
    (code.denote hcode.wellFormed
        (closedPaletteSignature P.palette)).evaluate
          (fun boundary => Fin.elim0 (Fin.cast hclosed boundary)) =
      (d : P.K) ^ code.shape.circles *
        holant P.palette
          (hcode.recoveredPlaneInput P code hclosed).val := by
  exact recoveredRawCode_evaluate P.palette code hcode.wellFormed
    hclosed hcode.colorConsistent.2

/-- Without free circles, recovery preserves the closed value literally. -/
theorem PalettePlaneCode.recoveredPlaneInput_evaluate_circleFree
    {d : ℕ} (P : Presentation d)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hcode : PalettePlaneCode P.palette code)
    (hclosed : code.shape.boundaryCount = 0)
    (hcircles : code.shape.circles = 0) :
    (code.denote hcode.wellFormed
        (closedPaletteSignature P.palette)).evaluate
          (fun boundary => Fin.elim0 (Fin.cast hclosed boundary)) =
      holant P.palette
        (hcode.recoveredPlaneInput P code hclosed).val := by
  simpa [hcircles] using
    hcode.recoveredPlaneInput_evaluate P code hclosed

/-- The recovered value equation also holds in the stated algebraic-number
semantics after applying the presentation's embedding. -/
theorem PalettePlaneCode.recoveredPlaneInput_denotation
    {d : ℕ} (P : Presentation d)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hcode : PalettePlaneCode P.palette code)
    (hclosed : code.shape.boundaryCount = 0) :
    P.intoQbar
        ((code.denote hcode.wellFormed
          (closedPaletteSignature P.palette)).evaluate
            (fun boundary => Fin.elim0 (Fin.cast hclosed boundary))) =
      (d : Qbar) ^ code.shape.circles *
        holant P.denotation
          (hcode.recoveredPlaneInput P code hclosed).val := by
  rw [hcode.recoveredPlaneInput_evaluate P code hclosed,
    map_mul, map_pow, map_natCast,
    P.holant_denotation]

/-- Evaluating the same numeric code directly over `ℚ̄` gives the Holant
value of the recovered input under the denoted palette. -/
theorem PalettePlaneCode.recoveredPlaneInput_qbar_evaluate
    {d : ℕ} (P : Presentation d)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hcode : PalettePlaneCode P.palette code)
    (hclosed : code.shape.boundaryCount = 0) :
    (code.denote hcode.wellFormed
        (closedPaletteSignature P.denotation)).evaluate
          (fun boundary => Fin.elim0 (Fin.cast hclosed boundary)) =
      (d : Qbar) ^ code.shape.circles *
        holant P.denotation
          (hcode.recoveredPlaneInput P code hclosed).val := by
  let assignment : Fin code.shape.boundaryCount → Fin d :=
    fun boundary => Fin.elim0 (Fin.cast hclosed boundary)
  have hsig :
      (fun vertex values =>
        closedPaletteSignature P.denotation
          (code.shape.arity vertex) (code.signatureCode vertex) values) =
      (fun vertex values =>
        P.intoQbar (closedPaletteSignature P.palette
          (code.shape.arity vertex) (code.signatureCode vertex) values)) := by
    funext vertex values
    change closedPaletteSignature (P.palette.map P.intoQbar)
        (code.shape.arity vertex) (code.signatureCode vertex) values = _
    exact closedPaletteSignature_map P.intoQbar P.palette
      (code.signatureCode vertex) values
  have hmap := ShapeCode.evaluate_mapCoefficients P.intoQbar code.shape
    hcode.wellFormed
    (fun vertex values => closedPaletteSignature P.palette
      (code.shape.arity vertex) (code.signatureCode vertex) values)
    assignment
  change
    (code.shape.denote hcode.wellFormed
      (fun vertex values => closedPaletteSignature P.denotation
        (code.shape.arity vertex) (code.signatureCode vertex) values)).evaluate
        assignment = _
  rw [hsig, hmap]
  exact hcode.recoveredPlaneInput_denotation P code hclosed

end Undec.Core.Holant.Bridge
