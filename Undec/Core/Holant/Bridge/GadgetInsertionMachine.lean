module

public import Undec.Core.Holant.Bridge.GadgetFamilyLookup
public import Undec.Core.Holant.Diagram.CodeLabelledInsertionAssemblerMachine

/-!
# Checked insertion for one certified palette replacement

For a selected foreign host vertex, the fixed family supplies a genuine
source-palette gadget. Its shape and interface certificates form the direct
component input of the generic assembler. The composition computes the
same labelled code as the semantic one-step replacement.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Complexity

namespace ClosedPalettePlaneCode

variable {d : ℕ} (P : Presentation d)
variable (newLeft newRight : List (Statement.Signature P.K d))

/-- The direct machine input for one certified source-palette replacement. -/
noncomputable def replacementComponents
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed)) :
    LabelledCode.SelectedInsertionComponents
      (fun _ => Bool × ℕ) :=
  ⟨(⟨host.code, host.plane.wellFormed, removed⟩,
      (host.replacement P newLeft newRight family
        removed hforeign).gadget),
    ⟨(host.replacement P newLeft newRight family
      removed hforeign).plane.wellFormed,
      (host.replacement P newLeft newRight family
        removed hforeign).interfaceEq⟩⟩

/-- Checked input assembly agrees with the semantic replacement input. -/
theorem replacementComponents_toChecked
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed)) :
    (host.replacementComponents P newLeft newRight
      family removed hforeign).toChecked =
        host.replacementInput P newLeft newRight
          family removed hforeign := by
  rfl

/-- The finite assembled insertion program computes exactly the code in
the one-step semantic replacement. Its input is the certified component
pair; producing that pair from the scanned host is a separate machine. -/
theorem replaceForeign_code_eq_insertFromComponents
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed)) :
    (host.replaceForeign P newLeft newRight
      family removed hforeign).code =
    (LabelledCode.insertFromSelectedComponentsProgramRawBacked
      closedVertexLabelEncoding).run
        (host.replacementComponents P newLeft newRight
          family removed hforeign) := by
  rw [LabelledCode.insertFromSelectedComponentsProgramRawBacked_run,
    host.replacementComponents_toChecked]
  rfl

end ClosedPalettePlaneCode

end Undec.Core.Holant.Bridge
