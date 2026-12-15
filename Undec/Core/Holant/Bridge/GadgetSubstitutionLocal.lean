module

public import Undec.Core.Holant.Bridge.ChallengePalettePlanarInsertion
public import Undec.Core.Holant.Bridge.PaletteExtension

/-!
# Local palette legality for substituting an adjoined signature

A host may use one label outside the source palette at the selected vertex.
After replacing that vertex, every surviving host label and every gadget
label is in the source palette. The geometric and bipartite certificates are
transported through the extended palette's ordinary insertion theorem.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Diagram.LabelledCode

/-- Every vertex except the selected one belongs to the smaller palette. -/
def PaletteSupportedAwayFrom
    {K : Type} {d : ℕ}
    (palette : Palette K d)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (removed : Fin code.shape.vertexCount) : Prop :=
  ∀ vertex : Fin code.shape.vertexCount,
    vertex ≠ removed →
      PaletteLabelValid palette (code.shape.arity vertex)
        (code.signatureCode vertex)

/-- Old labels remain valid after appending signatures on either side. -/
theorem PaletteLabelValid.extend
    {K : Type} {d : ℕ}
    (palette : Palette K d)
    (newLeft newRight : List (Statement.Signature K d))
    (arity : ℕ) (label : Bool × ℕ)
    (hvalid : PaletteLabelValid palette arity label) :
    PaletteLabelValid (palette.extend newLeft newRight)
      arity label := by
  obtain ⟨index, hindex, harity⟩ := hvalid
  rcases label with ⟨side, number⟩
  cases side with
  | false =>
      change Fin palette.left.length at index
      refine ⟨⟨index.val, by
        have hbound : index.val < palette.left.length := index.isLt
        simp [Palette.extend, paletteSide]
        omega⟩,
        hindex, ?_⟩
      simpa [Palette.extend, paletteSide,
        List.get_eq_getElem, List.getElem_append_left] using harity
  | true =>
      change Fin palette.right.length at index
      refine ⟨⟨index.val, by
        have hbound : index.val < palette.right.length := index.isLt
        simp [Palette.extend, paletteSide]
        omega⟩,
        hindex, ?_⟩
      simpa [Palette.extend, paletteSide,
        List.get_eq_getElem, List.getElem_append_left] using harity

theorem PaletteSupported.extend
    {K : Type} {d : ℕ}
    (palette : Palette K d)
    (newLeft newRight : List (Statement.Signature K d))
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hsupported : PaletteSupported palette code) :
    PaletteSupported (palette.extend newLeft newRight) code := by
  intro vertex
  exact PaletteLabelValid.extend palette newLeft newRight
    _ _ (hsupported vertex)

/-- Excision removes the only vertex that may use an adjoined label. -/
theorem PaletteSupportedAwayFrom.exciseDependent
    {K : Type} {d : ℕ}
    (palette : Palette K d)
    (input : ValidVertexExcisionInputDependent
      (fun _ => Bool × ℕ))
    (haway : PaletteSupportedAwayFrom palette
      input.code input.removed) :
    PaletteSupported palette
      (LabelledCode.exciseDependent input) := by
  intro vertex
  let old :=
    (input.code.shape.survivingVertexEquiv
      input.removed).symm vertex
  have harity :
      (LabelledCode.exciseDependent input).shape.arity vertex =
        input.code.shape.arity old.val :=
    input.code.shape.exciseVertex_arity
      input.wellFormed input.removed vertex
  have hlabel :
      (LabelledCode.exciseDependent input).signatureCode vertex =
        input.code.signatureCode old.val := by
    simp [LabelledCode.exciseDependent, old]
  simpa only [harity, hlabel] using
    haway old.val old.property

/-- The insertion output uses only source-palette labels when the removed
host vertex is the only possible foreign label. -/
theorem PaletteSupportedAwayFrom.insertOrientedDependent
    {K : Type} {d : ℕ}
    (palette : Palette K d)
    (input : ValidOrientedInsertionInputDependent
      (fun _ => Bool × ℕ))
    (haway : PaletteSupportedAwayFrom palette
      input.host input.removed)
    (hgadget : PaletteSupported palette input.gadget) :
    PaletteSupported palette
      (LabelledCode.insertOrientedDependent input) := by
  have hcut := PaletteSupportedAwayFrom.exciseDependent
    palette input.hostExcision haway
  have hreverse := PaletteSupported.reverseBoundaryDependent
    palette input.gadget hgadget
  have hprepared := PaletteSupported.disjointUnionDependent palette
    (LabelledCode.exciseDependent input.hostExcision)
    (LabelledCode.reverseBoundaryDependent input.gadget)
    hcut hreverse
  exact PaletteSupported.glueInterfaceDependent palette
    (LabelledCode.prepareOrientedInsertionDependent input) hprepared

/-- One replacement in a closed extended-palette plane code produces a
closed source-palette plane code. The boundary condition is the precise
colour obligation on the inserted gadget. -/
theorem PalettePlaneCode.insertOrientedDependent_adjoined
    {K : Type} {d : ℕ}
    (palette : Palette K d)
    (newLeft newRight : List (Statement.Signature K d))
    (input : ValidOrientedInsertionInputDependent
      (fun _ => Bool × ℕ))
    (hhost : PalettePlaneCode
      (palette.extend newLeft newRight) input.host)
    (hgadget : PalettePlaneCode palette input.gadget)
    (hclosed : input.host.shape.boundaryCount = 0)
    (haway : PaletteSupportedAwayFrom palette
      input.host input.removed)
    (hboundary : BoundaryMeetsSide input.gadget
      (input.host.signatureCode input.removed).1) :
    PalettePlaneCode palette
        (LabelledCode.insertOrientedDependent input) ∧
      (LabelledCode.insertOrientedDependent input).shape.boundaryCount = 0 := by
  have hgadgetExtended : PalettePlaneCode
      (palette.extend newLeft newRight) input.gadget :=
    { wellFormed := hgadget.wellFormed
      planar := hgadget.planar
      colorConsistent :=
        ⟨PaletteSupported.extend palette newLeft newRight
            input.gadget hgadget.colorConsistent.1,
          hgadget.colorConsistent.2⟩ }
  obtain ⟨hextended, hclosedOutput⟩ :=
    PalettePlaneCode.insertOrientedDependent_closed
      (palette.extend newLeft newRight) input
      hhost hgadgetExtended hclosed hboundary
  refine ⟨?_, hclosedOutput⟩
  exact { wellFormed := hextended.wellFormed
          planar := hextended.planar
          colorConsistent :=
            ⟨PaletteSupportedAwayFrom.insertOrientedDependent
                palette input haway hgadget.colorConsistent.1,
              hextended.colorConsistent.2⟩ }

end Undec.Core.Holant.Bridge
