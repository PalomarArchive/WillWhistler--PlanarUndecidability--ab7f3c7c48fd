module

public import Undec.Core.Holant.Bridge.ChallengePaletteBoundaryDisjoint
public import Undec.Core.Holant.Bridge.ChallengePaletteInterfaceGlue

/-!
# Assembling boundary colours for oriented insertion

The prepared interface is the disjoint union of a host with one vertex
excised and a boundary-reversed gadget. Its boundary-colour table is the
host table followed by the reversed gadget table. The remaining local
condition concerns the newly exposed host cut legs.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Diagram.LabelledCode

/-- The explicit boundary-colour table of an oriented insertion before
the interface pairs are closed. -/
noncomputable def preparedInsertionBoundaryColour
    (input : ValidOrientedInsertionInputDependent (fun _ => Bool × ℕ))
    (hostColour :
      Fin (exciseDependent input.hostExcision).shape.boundaryCount → Bool)
    (gadgetColour : Fin input.gadget.shape.boundaryCount → Bool) :
    Fin (prepareOrientedInsertionDependent input).shapeInput.input.code.boundaryCount →
      Bool :=
  disjointBoundaryColour
    (exciseDependent input.hostExcision)
    (reverseBoundaryDependent input.gadget)
    hostColour (reversedBoundaryColour input.gadget gadgetColour)

/-- Componentwise far-end certificates concatenate to a certificate for
the prepared interface. -/
theorem preparedInsertionBoundaryColour_valid
    (input : ValidOrientedInsertionInputDependent (fun _ => Bool × ℕ))
    (hostColour :
      Fin (exciseDependent input.hostExcision).shape.boundaryCount → Bool)
    (gadgetColour : Fin input.gadget.shape.boundaryCount → Bool)
    (hhost : BoundaryColoured
      (exciseDependent input.hostExcision) hostColour)
    (hgadget : BoundaryColoured input.gadget gadgetColour) :
    BoundaryColoured
      ⟨(prepareOrientedInsertionDependent input).shapeInput.input.code,
        (prepareOrientedInsertionDependent input).signatureCode⟩
      (preparedInsertionBoundaryColour input hostColour gadgetColour) := by
  have hreverse := BoundaryColoured.reverseBoundaryDependent
    input.gadget gadgetColour hgadget
  have hunion := BoundaryColoured.disjointUnionDependent
    (exciseDependent input.hostExcision)
    (reverseBoundaryDependent input.gadget)
    hostColour (reversedBoundaryColour input.gadget gadgetColour)
    hhost hreverse
  exact hunion

/-- A left interface colour comes from the corresponding exposed host
cut leg. -/
theorem preparedInsertionBoundaryColour_left
    (input : ValidOrientedInsertionInputDependent (fun _ => Bool × ℕ))
    (hostColour :
      Fin (exciseDependent input.hostExcision).shape.boundaryCount → Bool)
    (gadgetColour : Fin input.gadget.shape.boundaryCount → Bool)
    (port : Fin (input.host.shape.arity input.removed)) :
    preparedInsertionBoundaryColour input hostColour gadgetColour
        (Fin.cast
          (prepareOrientedInsertionDependent input).shapeInput.input.boundaryCount_eq.symm
          (ShapeCode.leftInterfaceIndex
            (outerBoundaryCount := input.host.shape.boundaryCount) port)) =
      hostColour
        (Fin.natAdd input.host.shape.boundaryCount port) := by
  let cut := exciseDependent input.hostExcision
  let reversed := reverseBoundaryDependent input.gadget
  have hindex :
      Fin.cast
          (prepareOrientedInsertionDependent input).shapeInput.input.boundaryCount_eq.symm
          (ShapeCode.leftInterfaceIndex
            (outerBoundaryCount := input.host.shape.boundaryCount) port) =
        Fin.castAdd reversed.shape.boundaryCount
          (Fin.natAdd input.host.shape.boundaryCount port) := by
    apply Fin.ext
    rfl
  rw [hindex]
  change Fin.addCases hostColour
    (reversedBoundaryColour input.gadget gadgetColour)
      (Fin.castAdd reversed.shape.boundaryCount
        (Fin.natAdd input.host.shape.boundaryCount port)) =
      hostColour (Fin.natAdd input.host.shape.boundaryCount port)
  exact Fin.addCases_left _

/-- With a constant-side gadget, every right interface colour is that
side, independently of the radial boundary reversal. -/
theorem preparedInsertionBoundaryColour_right_const
    (input : ValidOrientedInsertionInputDependent (fun _ => Bool × ℕ))
    (hostColour :
      Fin (exciseDependent input.hostExcision).shape.boundaryCount → Bool)
    (side : Bool)
    (port : Fin (input.host.shape.arity input.removed)) :
    preparedInsertionBoundaryColour input hostColour (fun _ => side)
        (Fin.cast
          (prepareOrientedInsertionDependent input).shapeInput.input.boundaryCount_eq.symm
          (ShapeCode.rightInterfaceIndex
            (outerBoundaryCount := input.host.shape.boundaryCount) port)) =
      side := by
  let cut := exciseDependent input.hostExcision
  have hindex :
      Fin.cast
          (prepareOrientedInsertionDependent input).shapeInput.input.boundaryCount_eq.symm
          (ShapeCode.rightInterfaceIndex
            (outerBoundaryCount := input.host.shape.boundaryCount) port) =
        Fin.natAdd cut.shape.boundaryCount
          (Fin.cast input.interfaceEq.symm port) := by
    apply Fin.ext
    rfl
  rw [hindex]
  change Fin.addCases hostColour
    (fun _ : Fin (reverseBoundaryDependent input.gadget).shape.boundaryCount => side)
      (Fin.natAdd cut.shape.boundaryCount
        (Fin.cast input.interfaceEq.symm port)) = side
  exact Fin.addCases_right _

/-- Opposite-colour host cut legs and constant-side gadget legs certify
the complete prepared interface layout. -/
theorem preparedInsertionBoundaryColour_opposite_const
    (input : ValidOrientedInsertionInputDependent (fun _ => Bool × ℕ))
    (hostColour :
      Fin (exciseDependent input.hostExcision).shape.boundaryCount → Bool)
    (side : Bool)
    (hcut : ∀ port : Fin (input.host.shape.arity input.removed),
      hostColour
        (Fin.natAdd input.host.shape.boundaryCount port) ≠ side) :
    (prepareOrientedInsertionDependent input).shapeInput.input.BoundaryColoursOpposite
      (preparedInsertionBoundaryColour input hostColour (fun _ => side)) := by
  intro port
  change Fin (input.host.shape.arity input.removed) at port
  have hleft := preparedInsertionBoundaryColour_left
    input hostColour (fun _ => side) port
  have hright := preparedInsertionBoundaryColour_right_const
    input hostColour side port
  convert hcut port using 1
  · exact hleft
  · exact hright

/-- Oriented insertion is colour-safe when every exposed host cut leg
reaches an opposite-colour vertex and every gadget boundary reaches a
vertex on the removed host vertex's side. The host's old outer legs may
carry arbitrary certified colours. -/
theorem PaletteColorConsistent.insertOrientedDependent_of_cutColours
    {K : Type} {d : ℕ} (palette : Palette K d)
    (input : ValidOrientedInsertionInputDependent (fun _ => Bool × ℕ))
    (hhost : PaletteColorConsistent palette input.host)
    (hgadget : PaletteColorConsistent palette input.gadget)
    (side : Bool)
    (hostColour :
      Fin (LabelledCode.exciseDependent input.hostExcision).shape.boundaryCount → Bool)
    (hhostBoundary : BoundaryColoured
      (LabelledCode.exciseDependent input.hostExcision) hostColour)
    (hcut : ∀ port : Fin (input.host.shape.arity input.removed),
      hostColour
        (Fin.natAdd input.host.shape.boundaryCount port) ≠ side)
    (hgadgetBoundary : BoundaryMeetsSide input.gadget side) :
    PaletteColorConsistent palette
      (LabelledCode.insertOrientedDependent input) := by
  have hgadgetColour : BoundaryColoured input.gadget (fun _ => side) :=
    hgadgetBoundary
  have hprepared := preparedInsertionBoundaryColour_valid
    input hostColour (fun _ => side)
    hhostBoundary hgadgetColour
  have hopposite := preparedInsertionBoundaryColour_opposite_const
    input hostColour side hcut
  exact PaletteColorConsistent.insertOrientedDependent_of_preparedBoundary
    palette input hhost hgadget
    (preparedInsertionBoundaryColour input hostColour (fun _ => side))
    hprepared hopposite

end Undec.Core.Holant.Bridge
