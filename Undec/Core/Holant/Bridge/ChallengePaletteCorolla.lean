module

public import Undec.Core.Holant.Bridge.ChallengeClosedLabelled
public import Undec.Core.Holant.Diagram.CodeLabelledCorollaDependentMachine
public import Undec.Core.Holant.Diagram.CodeLabelledOrderedGadgetDependentBridge

/-!
# Palette vertices as certified planar corollas

The generic encoded gadget calculus can use the same side tags, palette
indices, and decoder as closed problem instances. A selected source
signature has a one-vertex planar realization whose external tensor uses
the signature's declared port order. The two radial order reversals are
accounted for in the evaluation theorem.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Diagram.LabelledCode
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

/-- Select the left or right signature list using the same `Bool` tag as
the closed-input labelled encoding. -/
def paletteSide {K : Type} {d : ℕ}
    (palette : Palette K d) (side : Bool) :
    List (Statement.Signature K d) :=
  if side then palette.right else palette.left

/-- A vertex label refers to a real source signature on its stated side
and at its exact numeric arity. This prevents generic gadget operations
from silently treating an invalid label's zero decoder as a new source
signature. -/
def PaletteLabelValid {K : Type} {d : ℕ}
    (palette : Palette K d) (arity : ℕ) (label : Bool × ℕ) : Prop :=
  ∃ index : Fin (paletteSide palette label.1).length,
    index.val = label.2 ∧
      ((paletteSide palette label.1).get index).arity = arity

/-- Every labelled vertex is a valid member of the fixed source palette.
The shape itself is checked separately for well-formedness and planarity. -/
def PaletteSupported {K : Type} {d : ℕ}
    (palette : Palette K d)
    (code : LabelledCode (fun _ => Bool × ℕ)) : Prop :=
  ∀ vertex : Fin code.shape.vertexCount,
    PaletteLabelValid palette (code.shape.arity vertex)
      (code.signatureCode vertex)

/-- A selected palette vertex with every port exposed on the boundary. -/
def paletteCorolla {K : Type} {d : ℕ}
    (palette : Palette K d) (side : Bool)
    (index : Fin (paletteSide palette side).length) :
    LabelledCode (fun _ => Bool × ℕ) :=
  corollaDependent ((paletteSide palette side).get index).arity
    (side, index.val)

theorem paletteCorolla_supported {K : Type} {d : ℕ}
    (palette : Palette K d) (side : Bool)
    (index : Fin (paletteSide palette side).length) :
    PaletteSupported palette (paletteCorolla palette side index) := by
  intro vertex
  refine ⟨index, rfl, ?_⟩
  rfl

/-- The closed labelled diagram constructed from a well-formed input
retains an actual palette entry at every left and right vertex. -/
theorem closedLabelledCode_supported
    {K : Type} {d : ℕ} (palette : Palette K d)
    (code : RawCode) (hwell : code.WellFormed palette) :
    PaletteSupported palette
      (closedLabelledCode code hwell.2.2.1 hwell.2.2.2) := by
  intro vertex
  refine Fin.addCases ?_ ?_ vertex
  · intro left
    change PaletteLabelValid palette
      (closedVertexArity code (Fin.castAdd code.right.length left))
      (closedVertexLabel code (Fin.castAdd code.right.length left))
    rw [closedVertexLabel_left]
    let row := code.left.get left
    obtain ⟨hindex, harity⟩ :=
      hwell.1 row (List.get_mem code.left left)
    refine ⟨⟨row.label, hindex⟩, rfl, ?_⟩
    simpa [PaletteLabelValid, paletteSide, closedLabelledCode,
      closedShape, ShapeCode.closedMatching, closedVertexArity,
      closedVertexLabel, row] using harity.symm
  · intro right
    change PaletteLabelValid palette
      (closedVertexArity code (Fin.natAdd code.left.length right))
      (closedVertexLabel code (Fin.natAdd code.left.length right))
    rw [closedVertexLabel_right]
    let row := code.right.get right
    obtain ⟨hindex, harity⟩ :=
      hwell.2.1 row (List.get_mem code.right right)
    refine ⟨⟨row.label, hindex⟩, rfl, ?_⟩
    simpa [PaletteLabelValid, paletteSide, closedLabelledCode,
      closedShape, ShapeCode.closedMatching, closedVertexArity,
      closedVertexLabel, row] using harity.symm

/-- In particular, every certified planar problem input enters the
generic gadget layer with source-palette-supported labels. -/
theorem closedLabelledPlaneInput_supported
    {d : ℕ} (P : Presentation d) (input : PlaneInput P) :
    PaletteSupported P.palette
      (closedLabelledPlaneInput P input) :=
  closedLabelledCode_supported P.palette input.val input.property.1

/-- Merely changing the external boundary order keeps every source label
and every vertex arity. -/
theorem PaletteSupported.reverseBoundaryDependent
    {K : Type} {d : ℕ} (palette : Palette K d)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hsupported : PaletteSupported palette code) :
    PaletteSupported palette (reverseBoundaryDependent code) := by
  exact hsupported

private theorem castConstantLabel {source target : ℕ}
    (harity : source = target) (label : Bool × ℕ) :
    cast (congrArg (fun _ => Bool × ℕ) harity) label = label := by
  cases harity
  rfl

/-- Side-tagged palette membership is retained by a disjoint union. -/
theorem PaletteSupported.disjointUnionDependent
    {K : Type} {d : ℕ} (palette : Palette K d)
    (first second : LabelledCode (fun _ => Bool × ℕ))
    (hfirst : PaletteSupported palette first)
    (hsecond : PaletteSupported palette second) :
    PaletteSupported palette
      (LabelledCode.disjointUnionDependent first second) := by
  intro vertex
  refine Fin.addCases ?_ ?_ vertex
  · intro left
    have harity :
        (LabelledCode.disjointUnionDependent first second).shape.arity
          (Fin.castAdd second.shape.vertexCount left) =
        first.shape.arity left :=
      ShapeCode.disjointUnion_arity_castAdd first.shape second.shape left
    have hlabel :
        (LabelledCode.disjointUnionDependent first second).signatureCode
          (Fin.castAdd second.shape.vertexCount left) =
        first.signatureCode left := by
      simp [LabelledCode.disjointUnionDependent, castConstantLabel]
    simpa only [harity, hlabel] using hfirst left
  · intro right
    have harity :
        (LabelledCode.disjointUnionDependent first second).shape.arity
          (Fin.natAdd first.shape.vertexCount right) =
        second.shape.arity right :=
      ShapeCode.disjointUnion_arity_natAdd first.shape second.shape right
    have hlabel :
        (LabelledCode.disjointUnionDependent first second).signatureCode
          (Fin.natAdd first.shape.vertexCount right) =
        second.signatureCode right := by
      simp [LabelledCode.disjointUnionDependent, castConstantLabel]
    simpa only [harity, hlabel] using hsecond right

/-- Removing a vertex keeps every surviving palette index and arity. -/
theorem PaletteSupported.exciseDependent
    {K : Type} {d : ℕ} (palette : Palette K d)
    (input : ValidVertexExcisionInputDependent (fun _ => Bool × ℕ))
    (hsupported : PaletteSupported palette input.code) :
    PaletteSupported palette
      (LabelledCode.exciseDependent input) := by
  intro vertex
  let old :=
    ((input.code.shape.survivingVertexEquiv input.removed).symm vertex).val
  have harity :
      (LabelledCode.exciseDependent input).shape.arity vertex =
        input.code.shape.arity old :=
    input.code.shape.exciseVertex_arity
      input.wellFormed input.removed vertex
  have hlabel :
      (LabelledCode.exciseDependent input).signatureCode vertex =
        input.code.signatureCode old := by
    simp [LabelledCode.exciseDependent, old, castConstantLabel]
  simpa only [harity, hlabel] using hsupported old

/-- Closing a certified interface changes no vertex's source label or
arity. -/
theorem PaletteSupported.glueInterfaceDependent
    {K : Type} {d : ℕ} (palette : Palette K d)
    (input : ValidInterfaceGlueInputDependent (fun _ => Bool × ℕ))
    (hsupported : PaletteSupported palette
      ⟨input.shapeInput.input.code, input.signatureCode⟩) :
    PaletteSupported palette
      (LabelledCode.glueInterfaceDependent input) := by
  intro vertex
  let old := Fin.cast
    input.shapeInput.input.glueInterface_vertexCount vertex
  have harity :
      (LabelledCode.glueInterfaceDependent input).shape.arity vertex =
        input.shapeInput.input.code.arity old :=
    input.shapeInput.input.glueInterface_arity vertex
  have hlabel :
      (LabelledCode.glueInterfaceDependent input).signatureCode vertex =
        input.signatureCode old := by
    simp [LabelledCode.glueInterfaceDependent, old, castConstantLabel]
  simpa only [harity, hlabel] using hsupported old

/-- Oriented gadget insertion preserves the fixed source palette: every
output vertex comes from either the surviving host or the inserted gadget.
The inserted gadget may have either side tag at a vertex; enforcing the
bipartite edge condition is a separate geometric obligation. -/
theorem PaletteSupported.insertOrientedDependent
    {K : Type} {d : ℕ} (palette : Palette K d)
    (input : ValidOrientedInsertionInputDependent (fun _ => Bool × ℕ))
    (hhost : PaletteSupported palette input.host)
    (hgadget : PaletteSupported palette input.gadget) :
    PaletteSupported palette
      (LabelledCode.insertOrientedDependent input) := by
  have hcut : PaletteSupported palette
      (LabelledCode.exciseDependent input.hostExcision) :=
    PaletteSupported.exciseDependent palette input.hostExcision hhost
  have hreverse : PaletteSupported palette
      (LabelledCode.reverseBoundaryDependent input.gadget) :=
    PaletteSupported.reverseBoundaryDependent palette input.gadget hgadget
  have hprepared : PaletteSupported palette
      (LabelledCode.preparedOrientedUnionDependent input) :=
    PaletteSupported.disjointUnionDependent palette
      (LabelledCode.exciseDependent input.hostExcision)
      (LabelledCode.reverseBoundaryDependent input.gadget)
      hcut hreverse
  have hfold := PaletteSupported.glueInterfaceDependent palette
    (LabelledCode.prepareOrientedInsertionDependent input)
    (show PaletteSupported palette
      ⟨(LabelledCode.prepareOrientedInsertionDependent input).shapeInput.input.code,
        (LabelledCode.prepareOrientedInsertionDependent input).signatureCode⟩
      from hprepared)
  exact hfold

theorem paletteCorolla_wellFormed {K : Type} {d : ℕ}
    (palette : Palette K d) (side : Bool)
    (index : Fin (paletteSide palette side).length) :
    (paletteCorolla palette side index).shape.WellFormed :=
  corollaDependent_wellFormed _ _

theorem paletteCorolla_isComponentwiseOuterPlane
    {K : Type} {d : ℕ}
    (palette : Palette K d) (side : Bool)
    (index : Fin (paletteSide palette side).length) :
    (Undec.Core.Holant.Source.canonicalMap
      (paletteCorolla palette side index).shape
      (paletteCorolla_wellFormed palette side index)).HasTotalGenus 0 :=
  corollaDependent_isComponentwiseOuterPlane _ _

/-- The closed-instance palette decoder reverses vertex ports, and the
radial corolla reverses them again: the exposed tensor is exactly the
selected source signature. -/
theorem paletteCorolla_evaluate
    {K : Type} [CommSemiring K] {d : ℕ}
    (palette : Palette K d) (side : Bool)
    (index : Fin (paletteSide palette side).length)
    (assignment :
      Fin ((paletteSide palette side).get index).arity → Fin d) :
    ((paletteCorolla palette side index).denote
      (paletteCorolla_wellFormed palette side index)
      (closedPaletteSignature palette)).evaluate assignment =
        ((paletteSide palette side).get index).table assignment := by
  calc
    _ = closedPaletteSignature palette
          ((paletteSide palette side).get index).arity
          (side, index.val) (assignment ∘ Fin.revPerm) := by
      exact evaluate_denote_corollaDependent _ _ _ assignment
    _ = ((paletteSide palette side).get index).table assignment := by
      cases side with
      | false =>
          change Fin palette.left.length at index
          change Fin (palette.left.get index).arity → Fin d at assignment
          change closedPaletteSignature palette
            (palette.left.get index).arity (false, index.val)
              (assignment ∘ Fin.revPerm) =
            (palette.left.get index).table assignment
          simp [closedPaletteSignature, Function.comp_def,
            Fin.revPerm_apply, Fin.rev_rev]
      | true =>
          change Fin palette.right.length at index
          change Fin (palette.right.get index).arity → Fin d at assignment
          change closedPaletteSignature palette
            (palette.right.get index).arity (true, index.val)
              (assignment ∘ Fin.revPerm) =
            (palette.right.get index).table assignment
          simp [closedPaletteSignature, Function.comp_def,
            Fin.revPerm_apply, Fin.rev_rev]

/-- The decoded typed ordered gadget has the same palette tensor at its
external boundary. -/
theorem paletteCorolla_orderedGadget_evaluate
    {K : Type} [CommSemiring K] {d : ℕ}
    (palette : Palette K d) (side : Bool)
    (index : Fin (paletteSide palette side).length)
    (assignment :
      Fin ((paletteSide palette side).get index).arity → Fin d) :
    (decodedOrderedGadgetDependent
      (paletteCorolla palette side index)
      (paletteCorolla_wellFormed palette side index)
      (closedPaletteSignature palette)).evaluate assignment =
        ((paletteSide palette side).get index).table assignment := by
  calc
    _ = ((paletteCorolla palette side index).denote
          (paletteCorolla_wellFormed palette side index)
          (closedPaletteSignature palette)).evaluate assignment := by
      exact evaluate_decodedOrderedGadgetDependent
        (paletteCorolla palette side index)
        (paletteCorolla_wellFormed palette side index)
        (closedPaletteSignature palette) assignment
    _ = _ := paletteCorolla_evaluate palette side index assignment

/-- A fixed-arity standard two-tape machine prints a corolla carrying a
side tag and palette index, in the same raw-backed representation used by
the dependent gadget constructors. -/
noncomputable def paletteCorollaProgramRawBacked (arity : ℕ) :
    Program (Bool × ℕ) (LabelledCode (fun _ => Bool × ℕ))
      (closedVertexLabelEncoding arity)
      (rawBackedBitEncoding closedVertexLabelEncoding) :=
  corollaDependentProgramRawBacked closedVertexLabelEncoding arity

theorem paletteCorolla_program_run
    {K : Type} {d : ℕ}
    (palette : Palette K d) (side : Bool)
    (index : Fin (paletteSide palette side).length) :
    (paletteCorollaProgramRawBacked
      ((paletteSide palette side).get index).arity).run
        (side, index.val) =
      paletteCorolla palette side index := by
  rfl

end Undec.Core.Holant.Bridge
