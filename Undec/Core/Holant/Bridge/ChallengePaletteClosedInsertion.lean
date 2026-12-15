module

public import Undec.Core.Holant.Bridge.ChallengePaletteInsertionBoundary
public import Undec.Core.Holant.Diagram.CodeExcisionBipartiteBoundary

/-!
# Colour-safe insertion into closed bipartite palette codes

For a closed host, every cut leg created by removing a vertex reaches
another vertex. The numeric excision lemma identifies its opposite side.
This supplies the host certificate required by the oriented insertion
bridge when the gadget's exposed legs meet vertices on the removed side.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Diagram.LabelledCode

/-- Every cut leg of a closed palette-labelled host reaches a vertex
opposite to the removed vertex. -/
theorem exciseDependent_cutBoundaryOpposite_of_closed
    (input : ValidVertexExcisionInputDependent (fun _ => Bool × ℕ))
    (hclosed : input.code.shape.boundaryCount = 0)
    (hcolour : BipartiteEdges input.code)
    (port : Fin (input.code.shape.arity input.removed)) :
    (LabelledCode.exciseDependent input).shape.BoundaryEndColour
      (fun vertex =>
        ((LabelledCode.exciseDependent input).signatureCode vertex).1)
      (Fin.natAdd input.code.shape.boundaryCount port)
      (!(input.code.signatureCode input.removed).1) := by
  let code := input.code.shape
  let colour : Fin code.vertexCount → Bool :=
    fun vertex => (input.code.signatureCode vertex).1
  have hshape := code.exciseVertex_cutBoundaryEndColour
    input.wellFormed input.removed colour hcolour hclosed port
  change (code.exciseVertex input.wellFormed input.removed).BoundaryEndColour
    (fun vertex =>
      ((LabelledCode.exciseDependent input).signatureCode vertex).1)
    (Fin.natAdd code.boundaryCount port)
    (!colour input.removed)
  have hcolourEq :
      (fun vertex : Fin (code.vertexCount - 1) =>
        ((LabelledCode.exciseDependent input).signatureCode vertex).1) =
      code.excisedVertexColour input.removed colour := by
    funext vertex
    simp [LabelledCode.exciseDependent,
      ShapeCode.excisedVertexColour, code, colour]
  rw [hcolourEq]
  exact hshape

/-- When the host has no old boundary, every boundary of its excision
is a cut leg of the opposite colour. -/
theorem exciseDependent_boundaryColoured_of_closed
    (input : ValidVertexExcisionInputDependent (fun _ => Bool × ℕ))
    (hclosed : input.code.shape.boundaryCount = 0)
    (hcolour : BipartiteEdges input.code) :
    BoundaryColoured (LabelledCode.exciseDependent input)
      (fun _ => !(input.code.signatureCode input.removed).1) := by
  intro boundary
  have hcount :
      (LabelledCode.exciseDependent input).shape.boundaryCount =
        input.code.shape.arity input.removed := by
    change input.code.shape.boundaryCount +
      input.code.shape.arity input.removed =
        input.code.shape.arity input.removed
    simp [hclosed]
  let port : Fin (input.code.shape.arity input.removed) :=
    Fin.cast hcount boundary
  have hindex : boundary =
      Fin.natAdd input.code.shape.boundaryCount port := by
    apply Fin.ext
    simp [port, hclosed]
  rw [hindex]
  exact exciseDependent_cutBoundaryOpposite_of_closed
    input hclosed hcolour port

/-- A closed bipartite host admits colour-safe oriented insertion of a
gadget whose exposed legs all meet vertices on the removed side. -/
theorem PaletteColorConsistent.insertOrientedDependent_closedHost
    {K : Type} {d : ℕ} (palette : Palette K d)
    (input : ValidOrientedInsertionInputDependent (fun _ => Bool × ℕ))
    (hhost : PaletteColorConsistent palette input.host)
    (hgadget : PaletteColorConsistent palette input.gadget)
    (hclosed : input.host.shape.boundaryCount = 0)
    (hgadgetBoundary : BoundaryMeetsSide input.gadget
      (input.host.signatureCode input.removed).1) :
    PaletteColorConsistent palette
      (LabelledCode.insertOrientedDependent input) := by
  let side := (input.host.signatureCode input.removed).1
  let hostColour : Fin
      (LabelledCode.exciseDependent input.hostExcision).shape.boundaryCount →
      Bool := fun _ => !side
  have hhostBoundary : BoundaryColoured
      (LabelledCode.exciseDependent input.hostExcision) hostColour :=
    exciseDependent_boundaryColoured_of_closed
      input.hostExcision hclosed hhost.2
  have hcut : ∀ port : Fin (input.host.shape.arity input.removed),
      hostColour
        (Fin.natAdd input.host.shape.boundaryCount port) ≠ side := by
    intro port
    exact Bool.not_ne_self side
  exact PaletteColorConsistent.insertOrientedDependent_of_cutColours
    palette input hhost hgadget side hostColour
    hhostBoundary hcut hgadgetBoundary

end Undec.Core.Holant.Bridge
