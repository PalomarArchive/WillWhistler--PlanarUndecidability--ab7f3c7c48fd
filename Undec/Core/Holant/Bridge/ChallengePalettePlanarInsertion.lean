module

public import Undec.Core.Holant.Bridge.ChallengePaletteClosedInsertion
public import Undec.Core.Holant.Source.ShapeOrientedInterfaceSubadditivity

/-!
# Planar palette-code certificates and closed-host insertion

An encoded palette gadget must have a well-formed shape, a planar cyclic
source, valid palette labels, and opposite colours along internal edges.
The closed-host insertion result combines the independent numeric
planarity theorem and the colour-safe labelled insertion theorem.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Diagram

/-- The geometric and palette certificate for an open encoded gadget.
The boundary may be nonempty; a separate boundary-end condition is supplied
where insertion needs one. -/
structure PalettePlaneCode
    {K : Type} {d : ℕ} (palette : Palette K d)
    (code : LabelledCode (fun _ => Bool × ℕ)) : Prop where
  wellFormed : code.shape.WellFormed
  planar :
    (Undec.Core.Holant.Source.canonicalMap
      code.shape wellFormed).IsPlanar
  colorConsistent : PaletteColorConsistent palette code

/-- Every certified statement instance yields a closed planar palette
code, including empty and disconnected instances. -/
theorem closedLabelledPlaneInput_palettePlaneCode
    {d : ℕ} (P : Presentation d) (input : PlaneInput P) :
    PalettePlaneCode P.palette (closedLabelledPlaneInput P input) :=
  { wellFormed := closedLabelledPlaneInput_wellFormed P input
    planar := closedLabelledPlaneInput_planar P input
    colorConsistent := closedLabelledPlaneInput_colorConsistent P input }

/-- A single source-palette corolla is a planar, colour-valid open code. -/
theorem paletteCorolla_palettePlaneCode
    {K : Type} {d : ℕ} (palette : Palette K d)
    (side : Bool)
    (index : Fin (paletteSide palette side).length) :
    PalettePlaneCode palette (paletteCorolla palette side index) :=
  { wellFormed := paletteCorolla_wellFormed palette side index
    planar := paletteCorolla_isComponentwiseOuterPlane
      palette side index
    colorConsistent := paletteCorolla_colorConsistent
      palette side index }

/-- Inserting a planar gadget at a vertex of a closed planar host keeps
all geometric and palette conditions when the gadget's boundary legs
reach vertices on the removed vertex's side. -/
theorem PalettePlaneCode.insertOrientedDependent_closedHost
    {K : Type} {d : ℕ} (palette : Palette K d)
    (input : LabelledCode.ValidOrientedInsertionInputDependent
      (fun _ => Bool × ℕ))
    (hhost : PalettePlaneCode palette input.host)
    (hgadget : PalettePlaneCode palette input.gadget)
    (hclosed : input.host.shape.boundaryCount = 0)
    (hboundary : BoundaryMeetsSide input.gadget
      (input.host.signatureCode input.removed).1) :
    PalettePlaneCode palette
      (LabelledCode.insertOrientedDependent input) := by
  let houtput := LabelledCode.insertOrientedDependent_wellFormed input
  refine ⟨houtput, ?_, ?_⟩
  · have hshape :=
      Undec.Core.Holant.Source.ShapeCode.substituteReversedBoundary_isPlanar
        input.host.shape input.hostWellFormed input.removed
        input.gadget.shape input.gadgetWellFormed
        input.interfaceEq
        hhost.planar hgadget.planar
    simpa only [LabelledCode.insertOrientedDependent_shape]
      using hshape
  · exact PaletteColorConsistent.insertOrientedDependent_closedHost
      palette input hhost.colorConsistent hgadget.colorConsistent
      hclosed hboundary

/-- A closed host remains closed after oriented insertion. -/
theorem PalettePlaneCode.insertOrientedDependent_closed
    {K : Type} {d : ℕ} (palette : Palette K d)
    (input : LabelledCode.ValidOrientedInsertionInputDependent
      (fun _ => Bool × ℕ))
    (hhost : PalettePlaneCode palette input.host)
    (hgadget : PalettePlaneCode palette input.gadget)
    (hclosed : input.host.shape.boundaryCount = 0)
    (hboundary : BoundaryMeetsSide input.gadget
      (input.host.signatureCode input.removed).1) :
    PalettePlaneCode palette
        (LabelledCode.insertOrientedDependent input) ∧
      (LabelledCode.insertOrientedDependent input).shape.boundaryCount = 0 := by
  exact ⟨hhost.insertOrientedDependent_closedHost palette input
      hgadget hclosed hboundary,
    (LabelledCode.insertOrientedDependent_boundaryCount input).trans
      hclosed⟩

end Undec.Core.Holant.Bridge
