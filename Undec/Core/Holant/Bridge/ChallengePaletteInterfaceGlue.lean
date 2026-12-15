module

public import Undec.Core.Holant.Bridge.ChallengePalettePairGlue
public import Undec.Core.Holant.Diagram.CodeGlueFoldBipartite

/-!
# Palette and colour preservation under complete interface gluing

The finite dependent labelled fold copies every vertex label. A boundary
colour table and opposite-colour condition certify its entire sequence of
pair glues. Combining that geometric certificate with palette membership
gives the exact local invariant needed after interface closure.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Diagram.LabelledCode

/-- A certified interface fold preserves both source-palette membership
and bipartite colours when all corresponding exposed legs have opposite
vertex-end colours. -/
theorem PaletteColorConsistent.glueInterfaceDependent
    {K : Type} {d : ℕ} (palette : Palette K d)
    (input : ValidInterfaceGlueInputDependent (fun _ => Bool × ℕ))
    (boundaryColour :
      Fin input.shapeInput.input.code.boundaryCount → Bool)
    (hconsistent : PaletteColorConsistent palette
      ⟨input.shapeInput.input.code, input.signatureCode⟩)
    (hboundary : BoundaryColoured
      ⟨input.shapeInput.input.code, input.signatureCode⟩
      boundaryColour)
    (hopposite :
      input.shapeInput.input.BoundaryColoursOpposite
        boundaryColour) :
    PaletteColorConsistent palette
      (LabelledCode.glueInterfaceDependent input) := by
  constructor
  · exact PaletteSupported.glueInterfaceDependent palette
      input hconsistent.1
  · let shapeInput := input.shapeInput.input
    let colour : Fin shapeInput.code.vertexCount → Bool :=
      fun vertex => (input.signatureCode vertex).1
    have hcertificate :
        shapeInput.BipartiteBoundaryCertificate
          colour boundaryColour :=
      ⟨hconsistent.2, hboundary, hopposite⟩
    have hshape :=
      ShapeCode.InterfaceCode.BipartiteBoundaryCertificate.glueInterface
      input.shapeInput.arity shapeInput
      colour boundaryColour hcertificate
    change shapeInput.glueInterface.IsBipartite
      (fun vertex =>
        (LabelledCode.glueInterfaceDependent input).signatureCode vertex |>.1)
    have hcolour :
        (fun vertex : Fin shapeInput.glueInterface.vertexCount =>
          (LabelledCode.glueInterfaceDependent input).signatureCode vertex |>.1) =
        (fun vertex => colour
          (Fin.cast shapeInput.glueInterface_vertexCount vertex)) := by
      funext vertex
      simp [LabelledCode.glueInterfaceDependent, colour, shapeInput]
    rw [hcolour]
    exact hshape

/-- The complete fold also retains the far-end colour of each outer
boundary. This gives a boundary certificate for the resulting open
palette-labelled gadget. -/
theorem BoundaryColoured.glueInterfaceDependent_outer
    {K : Type} {d : ℕ} (palette : Palette K d)
    (input : ValidInterfaceGlueInputDependent (fun _ => Bool × ℕ))
    (boundaryColour :
      Fin input.shapeInput.input.code.boundaryCount → Bool)
    (hconsistent : PaletteColorConsistent palette
      ⟨input.shapeInput.input.code, input.signatureCode⟩)
    (hboundary : BoundaryColoured
      ⟨input.shapeInput.input.code, input.signatureCode⟩
      boundaryColour)
    (hopposite :
      input.shapeInput.input.BoundaryColoursOpposite
        boundaryColour)
    (boundary : Fin input.shapeInput.outer) :
    (LabelledCode.glueInterfaceDependent input).shape.BoundaryEndColour
      (fun vertex =>
        (LabelledCode.glueInterfaceDependent input).signatureCode vertex |>.1)
      (Fin.cast
        input.shapeInput.input.glueInterface_boundaryCount.symm
        boundary)
      (boundaryColour
        (Fin.cast input.shapeInput.input.boundaryCount_eq.symm
          (ShapeCode.outerBoundaryIndex
            (interfaceArity := input.shapeInput.arity) boundary))) := by
  let shapeInput := input.shapeInput.input
  let colour : Fin shapeInput.code.vertexCount → Bool :=
    fun vertex => (input.signatureCode vertex).1
  have hcertificate :
      shapeInput.BipartiteBoundaryCertificate
        colour boundaryColour :=
    ⟨hconsistent.2, hboundary, hopposite⟩
  have houter :=
    ShapeCode.InterfaceCode.BipartiteBoundaryCertificate.glueInterface_outer
      input.shapeInput.arity shapeInput colour boundaryColour
      hcertificate boundary
  change shapeInput.glueInterface.BoundaryEndColour
    (fun vertex =>
      (LabelledCode.glueInterfaceDependent input).signatureCode vertex |>.1)
    (Fin.cast shapeInput.glueInterface_boundaryCount.symm boundary)
    (boundaryColour
      (Fin.cast shapeInput.boundaryCount_eq.symm
        (ShapeCode.outerBoundaryIndex
          (interfaceArity := input.shapeInput.arity) boundary)))
  have hcolour :
      (fun vertex : Fin shapeInput.glueInterface.vertexCount =>
        (LabelledCode.glueInterfaceDependent input).signatureCode vertex |>.1) =
      (fun vertex => colour
        (Fin.cast shapeInput.glueInterface_vertexCount vertex)) := by
    funext vertex
    simp [LabelledCode.glueInterfaceDependent, colour, shapeInput]
  rw [hcolour]
  exact houter

/-- Oriented insertion preserves the palette and bipartite edge condition
once the prepared union's exposed ends are certified and corresponding
interface colours are opposite. The remaining construction obligation is
to derive those certificates from a particular host and gadget. -/
theorem PaletteColorConsistent.insertOrientedDependent_of_preparedBoundary
    {K : Type} {d : ℕ} (palette : Palette K d)
    (input : ValidOrientedInsertionInputDependent (fun _ => Bool × ℕ))
    (hhost : PaletteColorConsistent palette input.host)
    (hgadget : PaletteColorConsistent palette input.gadget)
    (boundaryColour : Fin
      (LabelledCode.prepareOrientedInsertionDependent input).shapeInput.input.code.boundaryCount →
        Bool)
    (hboundary : BoundaryColoured
      ⟨(LabelledCode.prepareOrientedInsertionDependent input).shapeInput.input.code,
        (LabelledCode.prepareOrientedInsertionDependent input).signatureCode⟩
      boundaryColour)
    (hopposite :
      (LabelledCode.prepareOrientedInsertionDependent input).shapeInput.input.BoundaryColoursOpposite
        boundaryColour) :
    PaletteColorConsistent palette
      (LabelledCode.insertOrientedDependent input) := by
  have hcut : PaletteColorConsistent palette
      (LabelledCode.exciseDependent input.hostExcision) :=
    PaletteColorConsistent.exciseDependent palette input.hostExcision hhost
  have hreverse : PaletteColorConsistent palette
      (LabelledCode.reverseBoundaryDependent input.gadget) :=
    PaletteColorConsistent.reverseBoundaryDependent palette input.gadget hgadget
  have hprepared : PaletteColorConsistent palette
      (LabelledCode.preparedOrientedUnionDependent input) :=
    PaletteColorConsistent.disjointUnionDependent palette
      (LabelledCode.exciseDependent input.hostExcision)
      (LabelledCode.reverseBoundaryDependent input.gadget)
      hcut hreverse
  exact PaletteColorConsistent.glueInterfaceDependent palette
    (LabelledCode.prepareOrientedInsertionDependent input)
    boundaryColour
    (show PaletteColorConsistent palette
      ⟨(LabelledCode.prepareOrientedInsertionDependent input).shapeInput.input.code,
        (LabelledCode.prepareOrientedInsertionDependent input).signatureCode⟩
      from hprepared)
    hboundary hopposite

end Undec.Core.Holant.Bridge
