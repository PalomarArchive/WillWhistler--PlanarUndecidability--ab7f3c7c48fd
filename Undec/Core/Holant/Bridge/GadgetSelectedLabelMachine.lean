module

public import Undec.Core.Holant.Bridge.GadgetInsertionMachine
public import Undec.Core.Holant.Complexity.Structured.FramedListSelect

/-!
# Read the selected palette label and its fixed replacement

A selected host word contains a raw-backed labelled code and a binary
vertex index. The finite program projects the physical label list, selects
the indexed label, and passes it to the fixed replacement table. For a
certified foreign vertex, that table returns precisely the family gadget
and its projective scalar.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Encoding

local notation "labelEncoding" =>
  prodBitEncoding boolBitEncoding natBitEncoding

local notation "labelsEncoding" =>
  listBitEncoding labelEncoding

private noncomputable def rawSelectedLabelProgram :
    Program
      (LabelledCode (fun _ => Bool × ℕ) × ℕ)
      (Bool × ℕ)
      (prodBitEncoding closedLabelledRawBackedBitEncoding
        natBitEncoding)
      labelEncoding :=
  (selectFramedListGetD labelEncoding (false, 0)).comp
    ((swapProduct labelsEncoding natBitEncoding).comp
      (paletteLabelsCodeProgram.mapFirst natBitEncoding))

private theorem rawSelectedLabelProgram_run
    (code : LabelledCode (fun _ => Bool × ℕ))
    (index : ℕ) :
    rawSelectedLabelProgram.run (code, index) =
      (paletteLabels code)[index]?.getD (false, 0) := by
  simp [rawSelectedLabelProgram, paletteLabelsCodeProgram]

/-- Read the selected physical vertex's actual side-and-index label from
the complete raw-backed selected-host word. -/
noncomputable def selectedPaletteLabelProgram :
    Program (LabelledCode.SelectedVertexDependent
      (fun _ => Bool × ℕ))
      (Bool × ℕ)
      (LabelledCode.selectedVertexDependentBitEncoding
        closedVertexLabelEncoding)
      labelEncoding where
  run request := request.code.signatureCode request.vertex
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := fun request :
        LabelledCode.SelectedVertexDependent (fun _ => Bool × ℕ) =>
          (request.code, request.vertex.val))
      (function := fun request :
        LabelledCode.SelectedVertexDependent (fun _ => Bool × ℕ) =>
          request.code.signatureCode request.vertex)
      (raw := rawSelectedLabelProgram.outputSize)
    · intro request
      rfl
    · intro request
      rw [rawSelectedLabelProgram_run]
      simp [paletteLabels]
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun request :
        LabelledCode.SelectedVertexDependent (fun _ => Bool × ℕ) =>
          (request.code, request.vertex.val))
      (function := fun request :
        LabelledCode.SelectedVertexDependent (fun _ => Bool × ℕ) =>
          request.code.signatureCode request.vertex)
      (raw := rawSelectedLabelProgram.polytime)
    · intro request
      rfl
    · intro request
      rw [rawSelectedLabelProgram_run]
      simp [paletteLabels]

namespace FixedPaletteSubstitution

variable {d : ℕ} (P : Presentation d)
variable (newLeft newRight : List (Statement.Signature P.K d))
variable (family : FixedPaletteSubstitution P newLeft newRight)

/-- A standard polynomial-time TM2 reads the selected label and returns
its fixed gadget code and scalar as an option. -/
noncomputable def selectedReplacementDataProgram :=
  (family.lookupProgram P newLeft newRight).comp
    selectedPaletteLabelProgram

@[simp]
theorem selectedReplacementDataProgram_run
    (request : LabelledCode.SelectedVertexDependent
      (fun _ => Bool × ℕ)) :
    (family.selectedReplacementDataProgram
      P newLeft newRight).run request =
      (family.lookupProgram P newLeft newRight).run
        (request.code.signatureCode request.vertex) := rfl

end FixedPaletteSubstitution

namespace ClosedPalettePlaneCode

variable {d : ℕ} (P : Presentation d)
variable (newLeft newRight : List (Statement.Signature P.K d))

/-- A closed palette host with a chosen physical vertex, represented by
the same selected-host word that the machine reads. -/
def selectedVertexRequest
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (removed : Fin host.code.shape.vertexCount) :
    LabelledCode.SelectedVertexDependent
      (fun _ => Bool × ℕ) :=
  ⟨host.code, host.plane.wellFormed, removed⟩

/-- On a valid foreign vertex the costed lookup returns exactly the
replacement used in the semantic insertion theorem. -/
theorem selectedReplacementDataProgram_host
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed)) :
    (family.selectedReplacementDataProgram
      P newLeft newRight).run
        (host.selectedVertexRequest P newLeft newRight removed) =
      some ((host.replacement P newLeft newRight
        family removed hforeign).gadget,
        (host.replacement P newLeft newRight
          family removed hforeign).scalar) := by
  exact family.lookupProgram_hostReplacement
    P newLeft newRight host removed hforeign

end ClosedPalettePlaneCode

end Undec.Core.Holant.Bridge
